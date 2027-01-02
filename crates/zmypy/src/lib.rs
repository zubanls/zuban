use std::env::VarError;
use std::process::ExitCode;
use std::sync::Arc;

use cli_args::Cli;
use colored::Colorize as _;
pub use config::DiagnosticConfig;
pub use zuban_python::Diagnostics;

use config::{Mode, ModeChoice, ProjectOptions, find_config};
use vfs::{NormalizedPath, SimpleLocalFS, VfsHandler};
use zuban_python::{Project, RunCause};

pub fn run(cli: Cli) -> ExitCode {
    /*
     * TODO is this ever going to be needed anymore?
    if let Err(err) = licensing::verify_license_in_config_dir() {
        eprintln!("{err}");
        return ExitCode::from(10);
    }
    */

    let current_dir = std::env::current_dir().expect("Expected a valid working directory");
    const CWD_ERROR: &str = "Expected valid unicode in working directory";
    let current_dir = current_dir.into_os_string().into_string().expect(CWD_ERROR);
    with_exit_code(cli, current_dir, None)
}

fn with_exit_code(
    cli: Cli,
    current_dir: String,
    typeshed_path: Option<Arc<NormalizedPath>>,
) -> ExitCode {
    with_diagnostics_from_cli(cli, &current_dir, typeshed_path, |diagnostics, config| {
        let stdout = std::io::stdout();
        for diagnostic in diagnostics.issues.iter() {
            diagnostic
                .write_colored(&mut stdout.lock(), config, &current_dir)
                .unwrap()
        }
        if config.error_summary {
            if diagnostics.error_count() > 0 {
                println!("{}", diagnostics.summary().red().bold());
            } else {
                println!("{}", diagnostics.summary().green().bold());
            }
        }
        ExitCode::from((diagnostics.error_count() > 0) as u8)
    })
    .unwrap_or_else(|err| {
        eprintln!("{err}");
        ExitCode::FAILURE
    })
}

pub fn with_diagnostics_from_cli<T>(
    cli: Cli,
    current_dir: &str,
    typeshed_path: Option<Arc<NormalizedPath>>,
    callback: impl FnOnce(Diagnostics, &DiagnosticConfig) -> T,
) -> anyhow::Result<T> {
    tracing::info!("Zuban version {}", env!("CARGO_PKG_VERSION"));
    tracing::info!("Checking in {current_dir}");
    let (mut project, diagnostic_config) =
        project_from_cli(cli, current_dir, typeshed_path, |name| std::env::var(name))?;
    let diagnostics = project.diagnostics();
    Ok(callback(diagnostics?, &diagnostic_config))
}

fn project_from_cli(
    cli: Cli,
    current_dir: &str,
    typeshed_path: Option<Arc<NormalizedPath>>,
    lookup_env_var: impl Fn(&str) -> Result<String, VarError>,
) -> anyhow::Result<(Project, DiagnosticConfig)> {
    let (local_fs, options, diagnostic_config) =
        project_options_from_cli(cli, current_dir, typeshed_path, lookup_env_var)?;
    Ok((
        Project::new(local_fs, options, RunCause::TypeChecking),
        diagnostic_config,
    ))
}

fn project_options_from_cli(
    cli: Cli,
    current_dir: &str,
    typeshed_path: Option<Arc<NormalizedPath>>,
    lookup_env_var: impl Fn(&str) -> Result<String, VarError>,
) -> anyhow::Result<(Box<dyn VfsHandler>, ProjectOptions, DiagnosticConfig)> {
    let local_fs = SimpleLocalFS::without_watcher();
    let current_dir = local_fs.unchecked_abs_path(current_dir);
    let mut found = find_config(
        &local_fs,
        current_dir.clone(),
        cli.mypy_options.config_file.as_deref(),
        match cli.mode {
            Some(mode) => mode.into(),
            None => ModeChoice::Implicit(Mode::Default),
        },
        |_| (),
    )
    .map_err(|err| anyhow::anyhow!("Problem parsing Mypy config: {err}"))?;
    let mut options = found.project_options;
    if let Some(typeshed_path) = typeshed_path {
        options.settings.typeshed_path = Some(typeshed_path);
    }

    options.settings.try_to_apply_environment_variables(
        &local_fs,
        &found.most_probable_base,
        lookup_env_var,
    );

    let has_explicit_config_file = cli.mypy_options.config_file.is_some();

    cli_args::apply_flags(
        &local_fs,
        &mut options,
        &mut found.diagnostic_config,
        current_dir.clone(),
        cli,
        found.most_probable_base,
        found.config_path.as_deref(),
    );

    let files_and_dir = &mut options.settings.files_or_directories_to_check;
    if files_and_dir.is_empty()
        && has_explicit_config_file
        && let Some(config_path) = &found.config_path
        // Check if the config file is in a subdirectory and we should therefore check the current
        // dir, which probably makes more sense than (potentially) just checking the sub dir. This
        // came up on GitHub #455.
        && options
            .settings
            .mypy_path
            .iter()
            .all(|p| p.contains_sub_file(config_path))
    {
        options
            .settings
            .set_files_or_directories_to_check(
                &local_fs,
                &current_dir,
                found.config_path.as_deref(),
                [".".into()],
            )
            .expect("Need a valid glob path as a files argument");
    }

    Ok((Box::new(local_fs), options, found.diagnostic_config))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use clap::Parser as _;

    use super::*;

    fn diagnostics_with_env_lookup(
        cli: Cli,
        directory: &str,
        lookup_env_var: impl Fn(&str) -> Result<String, VarError>,
    ) -> anyhow::Result<Vec<String>> {
        let (mut project, diagnostic_config) = project_from_cli(
            cli,
            directory,
            Some(test_utils::typeshed_path()),
            lookup_env_var,
        )?;
        let diagnostics = project.diagnostics();
        let mut diagnostics = diagnostics?
            .issues
            .iter()
            .map(|d| {
                let mut s = d.as_string(&diagnostic_config, Some(directory));
                if cfg!(windows) {
                    s = s.replace('\\', "/")
                }
                s
            })
            .collect::<Vec<_>>();
        diagnostics.sort();
        Ok(diagnostics)
    }

    fn diagnostics(cli: Cli, directory: &str) -> Vec<String> {
        diagnostics_with_env_lookup(cli, directory, |_| Err(VarError::NotPresent)).unwrap()
    }

    fn expect_diagnostics_error(cli: Cli, directory: &str) -> String {
        diagnostics_with_env_lookup(cli, directory, |_| Err(VarError::NotPresent))
            .unwrap_err()
            .to_string()
    }

    fn init_options<'x>(
        current_dir: &str,
        args: impl IntoIterator<Item = &'x str>,
    ) -> ProjectOptions {
        project_options_from_cli(
            Cli::parse_from(std::iter::once("").chain(args.into_iter())),
            current_dir,
            None,
            |_| Err(VarError::NotPresent),
        )
        .unwrap()
        .1
    }

    #[test]
    fn test_diagnostics() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file pyproject.toml]
            [tool.mypy]
            strict = true

            [file foo.py]
            1()
            def foo(x) -> int: return 1

            [file README]
            Test that readme's are not type checked
            "#,
            false,
        );
        let d = || diagnostics(Cli::parse_from(vec![""]), test_dir.path());

        const NOT_CALLABLE: &str = "foo.py:1: error: \"int\" not callable  [operator]";
        assert_eq!(
            d(),
            vec![
                NOT_CALLABLE.to_string(),
                "foo.py:2: error: Function is missing a type annotation for one or more parameters  [no-untyped-def]"
                    .to_string()
            ]
        );

        test_dir.remove_file("pyproject.toml");

        assert_eq!(d(), vec![NOT_CALLABLE.to_string()]);
    }

    #[test]
    fn test_toml_1_1_syntax_in_pyproject() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file pyproject.toml]
            [tool.zuban]
            disable_error_code = ["\x61ssignment"]

            [tool.example]
            table = {
                key = "value",
            }
            trailing = { x = 1, }
            escape = "\e[0m"
            time = 07:32

            [file m.py]
            x: int = ""
            "#,
            false,
        );
        assert_eq!(
            diagnostics(Cli::parse_from([""]), test_dir.path()),
            Vec::<String>::new()
        );
    }

    #[test]
    fn test_invalid_pyproject_toml_is_an_error() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file pyproject.toml]
            [tool.zuban]
            strict = = true

            [file m.py]
            x: int = 1
            "#,
            false,
        );
        let err = expect_diagnostics_error(Cli::parse_from([""]), test_dir.path());
        assert!(
            err.starts_with("Problem parsing Mypy config: TOML parse error"),
            "{err}"
        );
    }

    #[test]
    fn test_pyproject_should_be_ignored_if_no_relevant_entry() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file pyproject.toml]

            [file setup.cfg]
            [mypy]
            exclude = "foo.py"

            [file foo.py]
            1()
            def foo(x: str) -> int: return 1
            [file bar.py]
            def bar(x) -> None: ...
            "#,
            false,
        );
        let d = || diagnostics(Cli::parse_from(vec![""]), test_dir.path());

        const NOT_CALLABLE: &str = "foo.py:1: error: \"int\" not callable  [operator]";

        let empty: [&str; _] = [];
        assert_eq!(d(), empty);

        test_dir.write_file("pyproject.toml", "[tool.mypy]");

        assert_eq!(d(), [NOT_CALLABLE]);

        test_dir.write_file("pyproject.toml", "[tool.zuban]");
        assert_eq!(d(), empty);

        // The Zuban config can overwrite mypy settings.
        test_dir.write_file(
            "pyproject.toml",
            "[tool.zuban]\ndisallow_untyped_defs = true",
        );
        const MISSING_ANNOTATION: &str = "bar.py:1: error: Function is missing a type \
                                          annotation for one or more parameters  [no-untyped-def]";
        assert_eq!(d(), [MISSING_ANNOTATION]);

        // Using --config-file should disable all other config files and only use the one
        // specified.
        assert_eq!(
            diagnostics(
                Cli::parse_from(vec!["", "--config-file", "pyproject.toml"]),
                test_dir.path()
            ),
            [MISSING_ANNOTATION, NOT_CALLABLE]
        );

        // If both the zuban config and the mypy section are available in pyproject.toml, that file
        // overwrites everything else.
        test_dir.write_file(
            "pyproject.toml",
            "[tool.zuban]\ndisallow_untyped_defs = true\n[tool.mypy]",
        );
        assert_eq!(d(), [MISSING_ANNOTATION, NOT_CALLABLE]);

        // mypy.ini doesn't change that.
        test_dir.write_file("mypy.ini", "[mypy]\nexclude = \"foo.py\"");
        assert_eq!(d(), [MISSING_ANNOTATION, NOT_CALLABLE]);
    }

    #[test]
    fn test_path_argument() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"

            [file foo.py]
            1()

            [file bar.py]
            1()

            "#,
            false,
        );
        let d = |cli_args: &[&str]| diagnostics(Cli::parse_from(cli_args), test_dir.path());

        const NOT_CALLABLE_FOO: &str = "foo.py:1: error: \"int\" not callable  [operator]";
        const NOT_CALLABLE_BAR: &str = "bar.py:1: error: \"int\" not callable  [operator]";
        // Relative paths
        assert_eq!(
            d(&["", "foo.py", "bar.py"]),
            vec![NOT_CALLABLE_BAR.to_string(), NOT_CALLABLE_FOO.to_string()]
        );
        assert_eq!(d(&["", "foo.py"]), vec![NOT_CALLABLE_FOO.to_string(),]);
        // Absolute path
        let foo_path = Path::new(test_dir.path()).join("foo.py");
        assert_eq!(
            d(&["", foo_path.to_str().unwrap()]),
            vec![NOT_CALLABLE_FOO.to_string(),]
        );

        // Now set a default path
        test_dir.write_file("mypy.ini", "[mypy]\nfiles = foo.py");
        assert_eq!(d(&[""]), vec![NOT_CALLABLE_FOO.to_string(),]);
        assert_eq!(d(&["", "bar.py"]), vec![NOT_CALLABLE_BAR.to_string(),]);
    }

    #[test]
    fn test_environment() {
        logging_config::setup_logging_for_tests();
        // We intentionally also test that dirs with dashes are also checked.
        let fixture = if cfg!(windows) {
            r#"
            [file venvs/venv/Scripts/python.exe]

            [file venvs/venv/site-packages/foo.py]

            [file venvs/venv/site-packages/bar.py]
            1()

            [file custom-zuban.toml]
            [tool.zuban]
            strict = true

            [file m.py]
            import foo

            [file test-dir/n.py]
            import foo
            "#
        } else {
            r#"
            [file venvs/venv/bin/python]

            [file venvs/venv/lib/python3.12/site-packages/foo.py]

            [file venvs/venv/lib/python3.12/site-packages/bar.py]
            1()

            [file venvs/venv/src/baz/baz/__init__.py]
            # Installing with pip install -e works similar to this
            my_baz = 1

            [file custom-zuban.toml]
            [tool.zuban]
            python_executable = "venvs/venv/bin/python"

            [file m.py]
            import foo

            [file test-dir/n.py]
            import foo
            "#
        };
        let test_dir = test_utils::write_files_from_fixture(fixture, false);
        let d = |cli_args: &[&str]| diagnostics(Cli::parse_from(cli_args), test_dir.path());

        let err = "error: Cannot find implementation or library stub for module named \"foo\"  [import-not-found]";
        // No venv information should fail to import
        assert_eq!(
            d(&[""]),
            [format!("m.py:1: {err}"), format!("test-dir/n.py:1: {err}"),]
        );
        // venv information via --python-executable should work
        let empty: [&str; _] = [];
        assert_eq!(
            d(&["", "--python-executable", "venvs/venv/bin/python"]),
            empty
        );

        // venv information via $VIRTUAL_ENV
        let ds = diagnostics_with_env_lookup(Cli::parse_from([""]), test_dir.path(), |name| {
            match name == "VIRTUAL_ENV" {
                true => Ok("venvs/venv".to_string()),
                false => Err(VarError::NotPresent),
            }
        });
        assert_eq!(ds.unwrap(), empty);

        if !cfg!(windows) {
            assert_eq!(d(&["", "--config-file", "custom-zuban.toml"]), empty);

            // Checking the venv explicitly
            let err = r#"venvs/venv/lib/python3.12/site-packages/bar.py:1: error: "int" not callable  [operator]"#;
            assert_eq!(
                d(&[
                    "",
                    "--config-file",
                    "custom-zuban.toml",
                    "venvs/venv/lib/python3.12/site-packages/bar.py"
                ]),
                [err]
            );
            assert_eq!(
                d(&[
                    "",
                    "--config-file",
                    "custom-zuban.toml",
                    "venvs/venv/lib/python3.12/site-packages/"
                ]),
                [err]
            );
            let err = expect_diagnostics_error(
                Cli::parse_from(["", "--config-file", "custom-zuban.toml", "venvs/"]),
                test_dir.path(),
            );
            assert!(err.starts_with("No Python files found to check"), "{err:?}");
        }
    }

    #[test]
    fn test_files_glob() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file foo/bar/mod1.py]
            1()

            [file foo/mod2.py]
            1()

            [file mod3.py]
            1()

            [file mypy.ini]
            [mypy]
            files = foo/*.py
            "#,
            false,
        );
        let d = |cli_args: &[&str]| diagnostics(Cli::parse_from(cli_args), test_dir.path());
        let expect_not_found = |cli_args: &[&str]| {
            expect_diagnostics_error(Cli::parse_from(cli_args), test_dir.path().into())
        };

        let err1 = "foo/bar/mod1.py:1: error: \"int\" not callable  [operator]";
        let err2 = "foo/mod2.py:1: error: \"int\" not callable  [operator]";
        let err3 = "mod3.py:1: error: \"int\" not callable  [operator]";

        assert_eq!(d(&[""]), [err2]);

        assert_eq!(d(&["", "foo/**/mod[1-9].py"]), [err1, err2]);
        assert_eq!(d(&["", "**/*.py"]), [err1, err2, err3]);
        assert_eq!(d(&["", "**/mod2.py"]), [err2]);
        assert_eq!(d(&["", "**/"]), [err1, err2, err3]);
        assert_eq!(d(&["", "**/mod?.py"]), [err1, err2, err3]);
        assert_eq!(d(&["", "*.py"]), [err3]);
        assert_eq!(d(&["", "foo"]), [err1, err2]);
        assert_eq!(d(&["", "./foo"]), [err1, err2]);
        assert_eq!(d(&["", "does-not-exist/../foo"]), [err1, err2]);
        // Same file twice
        assert_eq!(d(&["", "foo", "foo/mod2.py"]), [err1, err2]);

        expect_not_found(&["", "foo", "undefined-path"]);
        if cfg!(windows) {
            assert_eq!(
                expect_not_found(&["", "/foo/zuban/undefined-path"]),
                r"No Python files found to check for C:\foo\zuban\undefined-path"
            );
            assert_eq!(
                expect_not_found(&["", "/foo/zuban/undefined-path/*/baz/*"]),
                r"No Python files found to check in C:\foo\zuban\undefined-path\*\baz\*"
            );
        } else {
            assert_eq!(
                expect_not_found(&["", "/foo/zuban/undefined-path"]),
                "No Python files found to check for /foo/zuban/undefined-path"
            );
            assert_eq!(
                expect_not_found(&["", "/foo/zuban/undefined-path/*/baz/*"]),
                "No Python files found to check in /foo/zuban/undefined-path/*/baz/*"
            );
        }
    }

    #[test]
    fn test_files_relative_paths() {
        logging_config::setup_logging_for_tests();
        let mut project_options = config::ProjectOptions::mypy_default();
        let local_fs = SimpleLocalFS::without_watcher();
        let current_dir = local_fs.unchecked_abs_path("/a/b");
        let mut cli = Cli::parse_from([""]);
        cli.mypy_options.files = vec![
            "/a/b/baz.py".to_string(),
            "bla.py".to_string(),
            "/other/".to_string(),
            "/another".to_string(),
            "blub/bla/".to_string(),
            "blub/baz".to_string(),
            "blub/../not_in_blub".to_string(),
        ];
        cli_args::apply_flags(
            &local_fs,
            &mut project_options,
            &mut DiagnosticConfig::default(),
            current_dir.clone(),
            cli,
            current_dir,
            None,
        );
        let files: Vec<&str> = project_options
            .settings
            .files_or_directories_to_check
            .iter()
            .map(|p| p.as_str())
            .collect();
        if cfg!(target_os = "windows") {
            assert_eq!(
                files,
                vec![
                    r"\a\b\baz.py",
                    r"\a\b\bla.py",
                    r"\other",
                    r"\another",
                    r"\a\b\blub\bla",
                    r"\a\b\blub\baz",
                    r"\a\b\not_in_blub",
                ]
            )
        } else {
            assert_eq!(
                files,
                vec![
                    "/a/b/baz.py",
                    "/a/b/bla.py",
                    "/other",
                    "/another",
                    "/a/b/blub/bla",
                    "/a/b/blub/baz",
                    "/a/b/not_in_blub",
                ]
            )
        }
    }

    #[test]
    fn test_relative_dirs_in_output() {
        logging_config::setup_logging_for_tests();
        // Add files for both Windows and Unix
        let fixture = format!(
            r#"
            [file venv/bin/python]

            [file venv/pyvenv.cfg]
            include-system-site-packages = false
            version = 3.12.3

            [file venv/Lib/site-packages/invenv.py]
            [file venv/lib/python3.12/site-packages/invenv.py]

            [file pyproject.toml]
            [tool.zuban]
            [file folder1/m1.py]
            from folder2 import m2
            import invenv
            1()
            [file folder2/m2.py]
            from folder1 import m1
            import invenv
            ""()
            "#
        );
        let test_dir = test_utils::write_files_from_fixture(&fixture, false);
        let m1 = r#"m1.py:3: error: "int" not callable  [operator]"#;
        let m2 = r#"../folder2/m2.py:3: error: "str" not callable  [operator]"#;
        let all_issues = [m2, m1];

        let dir = &format!("{}/folder1", test_dir.path());
        let ds = diagnostics(Cli::parse_from([""]), dir);
        // By default within a subfolder we still show all issues
        assert_eq!(ds, all_issues);

        // List all diagnostics, not just current file for ..
        let ds = diagnostics(Cli::parse_from(["", ".."]), dir);
        assert_eq!(ds, all_issues);

        // List only current dir diagnostics, for .
        let ds = diagnostics(Cli::parse_from(["", "."]), dir);
        assert_eq!(ds, [m1]);

        // List only m2 diagnostics
        let ds = diagnostics(Cli::parse_from(["", "../folder2"]), dir);
        assert_eq!(ds, [m2]);
        let ds = diagnostics(Cli::parse_from(["", "../folder2/m2.py"]), dir);
        assert_eq!(ds, [m2]);

        test_dir.write_file("pyproject.toml", "");
        // List only m2 diagnostics but with an empty pyproject.toml, see also #330
        let ds = diagnostics(Cli::parse_from(["", "../folder2"]), dir);
        assert_eq!(ds, [m2]);
    }

    #[test]
    fn test_relative_dirs_with_relative_config() {
        // From GH #455
        logging_config::setup_logging_for_tests();
        let fixture = format!(
            r#"
            [file configs/zuban.toml]
            [tool.zuban]
            strict = true

            [file src/example.py]
            x: int = "5"

            "#
        );
        let test_dir = test_utils::write_files_from_fixture(&fixture, false);
        let configs_dir = &format!("{}/configs", test_dir.path());

        let err = "1: error: Incompatible types in assignment (expression has \
                    type \"str\", variable has type \"int\")  [assignment]";
        let ds = diagnostics(
            Cli::parse_from(["", "--config-file", "configs/zuban.toml"]),
            test_dir.path(),
        );
        // By default within a subfolder we still show all issues
        assert_eq!(ds, [format!("src/example.py:{err}")]);

        let ds = diagnostics(Cli::parse_from(["", "../src/example.py"]), configs_dir);
        assert_eq!(ds, [format!("../src/example.py:{err}")]);
        let ds = diagnostics(Cli::parse_from(["", "../src/"]), configs_dir);
        assert_eq!(ds, [format!("../src/example.py:{err}")]);
        let err = expect_diagnostics_error(Cli::parse_from([""]), configs_dir);
        assert_eq!(err, "No Python files found to check");
    }

    #[test]
    #[cfg(not(target_os = "windows"))]
    fn test_pth_file_link_to_type_checked_part() {
        // From GH #360
        logging_config::setup_logging_for_tests();
        let fixture = format!(
            r#"
            [file venv/bin/python]

            [file venv/pyvenv.cfg]
            include-system-site-packages = false
            version = 3.14.0

            [file venv/lib/python3.12/site-packages/__editable__.package.pth]
            ../../../../packages

            [file pyproject.toml]
            [tool.zuban]
            explicit_package_bases = true

            [file packages/m1.py]
            import m2
            from m2 import C
            reveal_type(m2)
            reveal_type(C)
            [file packages/m2.py]
            class C: ...
            "#
        );
        let test_dir = test_utils::write_files_from_fixture(&fixture, false);

        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            ds,
            [
                "packages/m1.py:3: note: Revealed type is \"types.ModuleType\"",
                "packages/m1.py:4: note: Revealed type is \"def () -> m2.C\""
            ]
        );
        test_dir.remove_file("pyproject.toml");

        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            ds,
            [
                "packages/m1.py:3: note: Revealed type is \"types.ModuleType\"",
                "packages/m1.py:4: note: Revealed type is \"def () -> m2.C\""
            ]
        );
    }

    #[test]
    fn correct_exit_code() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file with_note.py]
            reveal_type(1)

            [file empty.py]

            [file with_error.py]
            1()
            "#,
            false,
        );
        let c = |cli| {
            with_exit_code(
                cli,
                test_dir.path().into(),
                Some(test_utils::typeshed_path()),
            )
        };
        assert_eq!(c(Cli::parse_from(["", "with_note.py"])), ExitCode::SUCCESS);
        assert_eq!(c(Cli::parse_from(["", "empty.py"])), ExitCode::SUCCESS);
        assert_eq!(c(Cli::parse_from(["", "with_error.py"])), ExitCode::FAILURE);
    }

    #[test]
    fn no_python_files() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file foo/no_py_ending]
            1()
            "#,
            false,
        );
        let d = |cli_args: &[&str]| diagnostics(Cli::parse_from(cli_args), test_dir.path());
        let err = |cli_args: &[&str]| {
            expect_diagnostics_error(Cli::parse_from(cli_args), test_dir.path())
        };

        assert_eq!(
            d(&["", "foo/no_py_ending"]),
            ["foo/no_py_ending:1: error: \"int\" not callable  [operator]",]
        );
        assert!(err(&["", "foo/"]).starts_with("No Python files found to check for"));
        assert_eq!(err(&[""]), "No Python files found to check");
    }

    #[test]
    fn test_pyproject_with_mypy_config_dir_env_var() {
        // From https://github.com/zubanls/zubanls/issues/3
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file pyproject.toml]
            [project]
            name = "hello_zuban"
            version = "0.1.0"

            requires-python = ">= 3.12"
            dependencies = []

            [project.scripts]
            hello-zuban = "hello_zuban:entry_point"

            [tool.mypy]
            mypy_path = "$MYPY_CONFIG_FILE_DIR/source"
            files = ["$MYPY_CONFIG_FILE_DIR/source"]
            strict = true

            [file source/hello_zuban/__init__.py]
            from hello_zuban.hello import X
            from source.hello_zuban.hello import Z

            x = X()

            [file source/hello_zuban/hello.py]
            Z = 1
            class X: pass
            1()

            "#,
            false,
        );
        let d = || diagnostics(Cli::parse_from(vec![""]), test_dir.path());

        assert_eq!(
            d(),
            ["source/hello_zuban/hello.py:3: error: \"int\" not callable  [operator]"]
        );
    }

    #[test]
    fn test_editable_source() {
        logging_config::setup_logging_for_tests();
        // We intentionally also test that dirs with dashes are also checked.
        let test_dir = test_utils::write_files_from_fixture(
            if cfg!(windows) {
                r#"
                [file venv/bin/python]

                [file venv/pyvenv.cfg]
                include-system-site-packages = false
                version = 3.12.3

                [file venv/Lib/site-packages/frompth.pth]
                ../../..
                ../../frompth
                .

                [file venv/frompth/my_frompth/__init__.py]
                x = 1
                [file venv/frompth/my_frompth/py.typed]

                [file venv/Lib/site-packages/foo.py]

                [file venv/src/baz/baz/__init__.py]
                # Installing with pip install -e works similar to this
                my_baz = 1

                [file venv/src/baz/baz/py.typed]

                [file m.py]
                from typing import assert_type
                import foo
                from baz import my_baz
                reveal_type(my_baz)

                from my_frompth import x
                assert_type(x, int)
                "#
            } else {
                r#"
                [file venv/bin/python]

                [file venv/pyvenv.cfg]
                include-system-site-packages = false
                version = 3.12.3

                [file venv/lib/python3.12/site-packages/frompth.pth]
                # This adds the base path again, which should not recurse
                ../../../..
                ../../../frompth
                # This recurses with the same dir, should not cause a crash
                .

                [file venv/frompth/my_frompth/__init__.py]
                x = 1
                [file venv/frompth/my_frompth/py.typed]
                [file venv/frompth/venv.pth]
                # Introduce a recursion that should cause no problems
                ../lib/python3.12/site-packages

                [file venv/lib/python3.12/site-packages/foo.py]

                [file venv/src/baz/baz/__init__.py]
                # Installing with pip install -e works similar to this
                my_baz = 1

                [file venv/src/baz/baz/py.typed]

                [file m.py]
                from typing import assert_type
                import foo
                from baz import my_baz
                reveal_type(my_baz)

                from my_frompth import x
                assert_type(x, int)

                "#
            },
            false,
        );
        let d = |cli_args: &[&str]| diagnostics(Cli::parse_from(cli_args), test_dir.path());

        assert_eq!(
            d(&["", "--python-executable", "venv/bin/python"]),
            ["m.py:4: note: Revealed type is \"builtins.int\""]
        );

        assert_eq!(
            d(&[""]),
            ["m.py:4: note: Revealed type is \"builtins.int\""]
        );
    }

    #[test]
    fn test_pythonpath() {
        logging_config::setup_logging_for_tests();

        let test_dir = test_utils::write_files_from_fixture(
            r#"
                [file pkg1/bar.py]
                import bar
                import pkg1
                import base
                import doesnotexist
                import baz

                [file pkg2/baz.py]

                [file base.py]

                [file main.py]
                import bar
                import pkg1
                import base
                import doesnotexist
                import baz
                "#,
            false,
        );

        let pth = |dir: &str| {
            Path::new(test_dir.path())
                .join(dir)
                .into_os_string()
                .into_string()
                .unwrap()
        };

        for (var, value) in [
            ("PYTHONPATH", format!("{}:{}", pth("pkg1"), pth("pkg2"))),
            ("MYPYPATH", format!("{}:{}", pth("pkg1"), pth("pkg2"))),
        ] {
            let d = |file: &str| {
                diagnostics_with_env_lookup(Cli::parse_from(&["", file]), test_dir.path(), |s| {
                    match s {
                        _ if s == var => Ok(value.clone()),
                        _ => Err(VarError::NotPresent),
                    }
                })
                .unwrap()
            };
            assert_eq!(
                d("main.py"),
                ["main.py:4: error: Cannot find implementation or library \
                     stub for module named \"doesnotexist\"  [import-not-found]"]
            );
            assert_eq!(
                d("pkg1/bar.py"),
                [
                    "pkg1/bar.py:4: error: Cannot find implementation or library \
                     stub for module named \"doesnotexist\"  [import-not-found]"
                ]
            );
        }
    }

    #[test]
    fn test_gitignore() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file m.py]
            1()
            [file n.py]
            1()
            [file .gitignore]
            n.py
            "#,
            false,
        );
        let diagnostics = diagnostics(Cli::parse_from([""]), test_dir.path());

        assert_eq!(
            diagnostics,
            ["m.py:1: error: \"int\" not callable  [operator]"]
        );
    }

    #[test]
    fn test_read_file_only_once() {
        logging_config::setup_logging_for_tests();
        for mypy_path in ["['source/inner', 'source']", "['source', 'source/inner']"] {
            let fixture = format!(
                r#"
                [file pyproject.toml]
                [tool.zuban]
                mypy_path = {mypy_path}

                [file source/inner/m1.py]
                import m2
                from inner.m2 import C
                import source

                a: m2.C = C()
                b: C = m2.C()
                c: C = C()
                d: m2.C = m2.C()

                e: source.inner.m2.C = C()

                wrong1: source.inner.m2.C = 1

                [file source/inner/m2.py]
                class C: ...
                "#
            );
            let test_dir = test_utils::write_files_from_fixture(&fixture, false);
            let diagnostics = diagnostics(Cli::parse_from([""]), test_dir.path());

            assert_eq!(
                diagnostics,
                [
                    "source/inner/m1.py:12: error: Incompatible types in assignment (expression \
                     has type \"int\", variable has type \"C\")  [assignment]"
                ]
            );
        }
    }

    #[test]
    fn test_recognize_src_folder() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r"
            [file src/foo.py]
            import bar
            import other
            import other2
            [file src/bar.py]
            [file hello/other.py]
            import foo
            [file other2.py]
            import foo
            ",
            false,
        );
        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            ds,
            [
                "src/foo.py:2: error: Cannot find implementation or library stub \
                 for module named \"other\"  [import-not-found]"
            ]
        );

        let ds = diagnostics(
            Cli::parse_from(["", "--explicit-package-bases"]),
            test_dir.path(),
        );
        assert_eq!(ds.len(), 4);
    }

    #[test]
    fn test_src_folder_as_package() {
        // Regression from GH #325
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r"
            [file src/base.py]
            class Base: ...
            [file src/elems.py]
            from src.base import Base
            from .base import Base
            from src.base import where
            from src import which
            [file src/__init__.py]
            ",
            false,
        );
        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            ds,
            [
                r#"src/elems.py:3: error: Module "base" has no attribute "where"  [attr-defined]"#,
                r#"src/elems.py:4: error: Module "__init__" has no attribute "which"  [attr-defined]"#
            ]
        );
    }

    #[test]
    fn test_zuban_mode_choice() {
        // Discussed in #320
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r"
            [file m.py]
            def f():
                x: int = ''

            [file pyproject.toml]
            [tool.mypy]
            ",
            false,
        );
        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            ds,
            [
                r#"m.py:2: error: Incompatible types in assignment (expression has type "str", variable has type "int")  [assignment]"#,
            ]
        );
        test_dir.write_file("pyproject.toml", "[tool.mypy]\n[tool.zuban]\nmode = 'mypy'");
        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            ds,
            [
                r#"m.py:2: note: By default the bodies of untyped functions are not checked, consider using --check-untyped-defs  [annotation-unchecked]"#
            ]
        );
    }

    #[test]
    fn test_mode_matrix() {
        // Test without actually running the diagnostics/running the language server to avoid
        // initializing the expensive typeshed stuff again and again.
        let test_dir = test_utils::write_files_from_fixture(
            r"
            [file m.py]
            ",
            false,
        );

        let is_mypy = |args: &[&str]| {
            let options = init_options(test_dir.path(), args.iter().copied());
            let is_mypy = options.settings.mypy_compatible();

            // Ensure that the internal defaults are carried over as well:
            assert_eq!(is_mypy, !options.flags.check_untyped_defs);

            return is_mypy;
        };

        let is_mypy_empty_args = || is_mypy(&[]);
        let is_mypy_in_auto_mode = || {
            // Ensure that the explicit modes work as well
            assert!(!is_mypy(&["--mode", "default"]));
            assert!(is_mypy(&["--mode", "mypy"]));
            is_mypy(&["--mode", "auto"])
        };
        let is_mypy_empty_args_with_explicit_config_pyproject_toml = || is_mypy(&[]);
        let is_mypy_in_auto_mode_with_explicit_config_pyproject_toml = || {
            // Ensure that the explicit modes work as well
            assert!(!is_mypy(&[
                "--config-file",
                "pyproject.toml",
                "--mode",
                "default"
            ]));
            assert!(is_mypy(&[
                "--config-file",
                "pyproject.toml",
                "--mode",
                "mypy"
            ]));
            is_mypy(&["--config-file", "pyproject.toml", "--mode", "auto"])
        };

        let write_pyproject_toml = |has_zuban, has_mypy, mode: Option<&str>| {
            let zuban_section = match has_zuban {
                true => "[tool.zuban]\n",
                false => {
                    assert!(mode.is_none());
                    ""
                }
            };
            let mypy_section = match has_mypy {
                true => "[tool.mypy]\n",
                false => "",
            };
            let explicit_mode = match mode {
                Some(mode) => format!("mode = {mode:?}\n"),
                _ => "".into(),
            };
            test_dir.write_file(
                "pyproject.toml",
                &format!("{zuban_section}{explicit_mode}{mypy_section}"),
            );
        };

        let pyproject_zuban_section_only = |mode| write_pyproject_toml(true, false, mode);
        let pyproject_both_sections = |mode| write_pyproject_toml(true, true, mode);
        let pyproject_mypy_section_only = || write_pyproject_toml(false, true, None);
        let pyproject_empty = || write_pyproject_toml(false, false, None);

        // Test in the following order with every explicit/implicit mode:
        //
        // 1. pyproject.toml only
        // 2. pyproject.toml with mypy.ini/.mypy.ini/setup.cfg
        // 3. Only mypy.ini/.mypy.ini
        // 4. Only setup.cfg
        // 5. Combinations of mypy.ini/.mypy.ini/setup.cfg
        // 6. --config-file pyproject.toml when mypy.ini exists
        // 7. --config-file mypy.ini when pyproject.toml exists
        //
        // All pyproject.toml tests additionally have the following properties:
        //
        // a. Only tool.zuban section
        //    - 1. No explicit mode
        //    - 2. mode = default
        //    - 3. mode = mypy
        // b. Both tool.zuban and tool.mypy sections
        //    - 1. No explicit mode
        //    - 2. mode = default
        //    - 3. mode = mypy
        // c. Only tool.mypy section
        // d. Empty pyprojec.toml

        // (1a1)
        pyproject_zuban_section_only(None);
        assert!(!is_mypy_empty_args());
        assert!(!is_mypy_in_auto_mode());

        // (1a2)
        pyproject_zuban_section_only(Some("default"));
        assert!(!is_mypy_empty_args());
        assert!(!is_mypy_in_auto_mode());

        // (1a3)
        pyproject_zuban_section_only(Some("mypy"));
        assert!(is_mypy_empty_args());
        assert!(is_mypy_in_auto_mode());

        // (1b1)
        pyproject_both_sections(None);
        assert!(!is_mypy_empty_args());
        assert!(!is_mypy_in_auto_mode());

        // (1b2)
        pyproject_both_sections(Some("default"));
        assert!(!is_mypy_empty_args());
        assert!(!is_mypy_in_auto_mode());

        // (1b3)
        pyproject_both_sections(Some("mypy"));
        assert!(is_mypy_empty_args());
        assert!(is_mypy_in_auto_mode());

        // (1c)
        pyproject_mypy_section_only();
        assert!(!is_mypy_empty_args());
        assert!(is_mypy_in_auto_mode());

        // (1d)
        pyproject_empty();
        assert!(!is_mypy_empty_args());
        assert!(!is_mypy_in_auto_mode());

        for file_name in [".mypy.ini", "mypy.ini", "setup.cfg"] {
            for mypy_content in ["", "[mypy]"] {
                test_dir.write_file(file_name, mypy_content);
                println!("Write {file_name}");

                // (2a1)
                pyproject_zuban_section_only(None);
                assert!(!is_mypy_empty_args());
                assert!(!is_mypy_in_auto_mode());

                // (2a2)
                pyproject_zuban_section_only(Some("default"));
                assert!(!is_mypy_empty_args());
                assert!(!is_mypy_in_auto_mode());

                // (2a3)
                pyproject_zuban_section_only(Some("mypy"));
                assert!(is_mypy_empty_args());
                assert!(is_mypy_in_auto_mode());

                // (2b1)
                pyproject_both_sections(None);
                assert!(!is_mypy_empty_args());
                assert!(!is_mypy_in_auto_mode());

                // (2b2)
                pyproject_both_sections(Some("default"));
                assert!(!is_mypy_empty_args());
                assert!(!is_mypy_in_auto_mode());

                // (2b3)
                pyproject_both_sections(Some("mypy"));
                assert!(is_mypy_empty_args());
                assert!(is_mypy_in_auto_mode());

                // (2c)
                pyproject_mypy_section_only();
                assert!(!is_mypy_empty_args());
                assert!(is_mypy_in_auto_mode());

                // (2d)
                pyproject_empty();
                assert!(!is_mypy_empty_args());
                assert!(is_mypy_in_auto_mode());
            }
            test_dir.remove_file(file_name)
        }

        test_dir.remove_file("pyproject.toml");

        // (3)
        for file_name in [".mypy.ini", "mypy.ini"] {
            for mypy_content in ["", "[mypy]"] {
                test_dir.write_file(file_name, mypy_content);
                println!("Write {file_name}");

                assert!(!is_mypy_empty_args());
                assert!(is_mypy_in_auto_mode());

                test_dir.remove_file(file_name)
            }
        }

        // (4)
        test_dir.write_file("setup.cfg", "");
        assert!(!is_mypy_empty_args());
        assert!(!is_mypy_in_auto_mode());

        test_dir.write_file("setup.cfg", "[mypy]");
        assert!(!is_mypy_empty_args());
        assert!(is_mypy_in_auto_mode());

        // (5)
        for file_name in [".mypy.ini", "mypy.ini"] {
            test_dir.write_file(file_name, "[mypy]");
        }
        assert!(!is_mypy_empty_args());
        assert!(is_mypy_in_auto_mode());

        test_dir.remove_file("mypy.ini");
        assert!(!is_mypy_empty_args());
        assert!(is_mypy_in_auto_mode());

        // (6a1)
        pyproject_zuban_section_only(None);
        assert!(!is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(!is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6a2)
        pyproject_zuban_section_only(Some("default"));
        assert!(!is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(!is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6a3)
        pyproject_zuban_section_only(Some("mypy"));
        assert!(is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6b1)
        pyproject_both_sections(None);
        assert!(!is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(!is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6b2)
        pyproject_both_sections(Some("default"));
        assert!(!is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(!is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6b3)
        pyproject_both_sections(Some("mypy"));
        assert!(is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6c)
        pyproject_mypy_section_only();
        assert!(!is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (6d)
        pyproject_empty();
        assert!(!is_mypy_empty_args_with_explicit_config_pyproject_toml());
        assert!(!is_mypy_in_auto_mode_with_explicit_config_pyproject_toml());

        // (7)
        pyproject_both_sections(None);
        assert!(!is_mypy(&["--config-file", ".mypy.ini"]));
        assert!(is_mypy(&["--config-file", ".mypy.ini", "--mode", "mypy"]));
        assert!(!is_mypy(&[
            "--config-file",
            ".mypy.ini",
            "--mode",
            "default"
        ]));
        assert!(is_mypy(&["--config-file", ".mypy.ini", "--mode", "auto"]));

        pyproject_zuban_section_only(Some("default"));
        assert!(!is_mypy(&["--config-file", ".mypy.ini"]));
        assert!(is_mypy(&["--config-file", ".mypy.ini", "--mode", "mypy"]));
        assert!(!is_mypy(&[
            "--config-file",
            ".mypy.ini",
            "--mode",
            "default"
        ]));
        assert!(is_mypy(&["--config-file", ".mypy.ini", "--mode", "auto"]));

        pyproject_empty();
        assert!(!is_mypy(&["--config-file", ".mypy.ini"]));
        assert!(is_mypy(&["--config-file", ".mypy.ini", "--mode", "mypy"]));
        assert!(!is_mypy(&[
            "--config-file",
            ".mypy.ini",
            "--mode",
            "default"
        ]));
        assert!(is_mypy(&["--config-file", ".mypy.ini", "--mode", "auto"]));
    }

    #[test]
    fn test_mypy_config_with_explicit_mode() {
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r"
            [file m.py]
            1()
            def f(x):
                ''()

            [file mypy.ini]
            [mypy]
            disallow_untyped_defs = true
            ",
            false,
        );
        let not_int = "m.py:1: error: \"int\" not callable  [operator]";
        let missing_annotation =
            "m.py:2: error: Function is missing a type annotation  [no-untyped-def]";
        assert_eq!(
            diagnostics(Cli::parse_from(["", "--mode", "auto"]), test_dir.path()),
            [not_int, missing_annotation]
        );
        assert_eq!(
            diagnostics(Cli::parse_from(["", "--mode", "default"]), test_dir.path()),
            [
                not_int,
                missing_annotation,
                "m.py:3: error: \"str\" not callable  [operator]"
            ]
        );
    }

    #[test]
    fn strict_order_should_not_matter() {
        // From GH #371
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file m.py]
            from typing import Any
            def f(x): return x
            class X(Any): ...

            [file mypy.ini]
            [mypy]
            allow_untyped_defs = true
            strict = true
            "#,
            false,
        );
        let check = || {
            let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
            assert_eq!(
                ds,
                ["m.py:3: error: Class cannot subclass \"Any\" (has type \"Any\")  [misc]"]
            );
        };
        check();
        test_dir.write_file(
            "pyproject.toml",
            "[tool.zuban]\nallow_untyped_defs = true\nstrict = true",
        );
        check();
        test_dir.write_file(
            "pyproject.toml",
            "[tool.mypy]\nallow_untyped_defs = true\nstrict = true",
        );
        check();
    }

    #[test]
    fn ignore_extensions() {
        // From GH #392
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file file1.cpython-314-x86_64-linux-gnu.so]
            [file file1.pypy311-pp73-win_amd64.pyd]
            [file file1.pypy311-pp73-win_amd64.pyd]

            [file dir/__init__.py]
            [file dir/file2.pyd]
            [file dir/file2.so]
            [file dir/file2.dylib]

            [file namespace/file3.pyd]
            [file namespace/file3.so]
            [file namespace/file3.dylib]

            [file star_imp1.py]
            from file1 import *

            [file star_imp2.py]
            from dir.file2 import *

            [file star_imp3.py]
            from namespace.file3 import *

            [file star_imp.py]
            from file1 import *

            [file check.py]
            import file1
            from dir import file2
            from namespace import file3
            import dir
            import namespace

            import undefined1
            from dir import undefined2
            from namespace import undefined3

            from star_imp1 import something
            import star_imp1
            star_imp1.something
            from star_imp2 import something
            import star_imp2
            star_imp2.something
            from star_imp3 import something
            import star_imp3
            star_imp3.something

            file1.something
            file2.something
            file3.something
            dir.file2
            namespace.file3
            "#,
            false,
        );
        let ds = diagnostics(Cli::parse_from(["", "check.py"]), test_dir.path());
        assert_eq!(
            ds,
            [
                "check.py:7: error: Cannot find implementation or library \
                 stub for module named \"undefined1\"  [import-not-found]",
                "check.py:8: error: Module \"dir\" has no attribute \
                 \"undefined2\"  [attr-defined]",
                "check.py:9: error: Module \"namespace\" has no attribute \
                 \"undefined3\"  [attr-defined]",
            ]
        );
    }

    #[test]
    fn non_determinism_avoid_regression() {
        // From GH #412, this does not reproduce in normal tests, only in zmypy
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file main.py]
            class RClip:
              def __init__(self):
                self._db = None

              def clear_db(self):
                self._db = None

            def main():
              rclip = RClip()
              rclip.clear_db()

            [file test_rclip.py]
            from main import main

            main()
            "#,
            false,
        );
        let ds = diagnostics(
            Cli::parse_from(["", "--disallow-untyped-defs"]),
            test_dir.path(),
        );
        // The error should only appear once, not multiple times
        assert_eq!(
            ds.iter()
                .filter(|s| s
                    .starts_with("main.py:2: error: Function is missing a return type annotation"))
                .count(),
            1
        );
    }

    #[test]
    fn test_additional_paths() {
        // From GH #453
        logging_config::setup_logging_for_tests();
        if cfg!(unix) {
            let options = init_options(".", ["--extra-search-path", "/my-additional-path"]);
            assert_eq!(
                options
                    .settings
                    .prepended_site_packages
                    .iter()
                    .map(|normalized| normalized as &str)
                    .collect::<Vec<_>>(),
                ["/my-additional-path"]
            );
            let options = init_options(
                ".",
                [
                    "--extra-search-path",
                    "/my-additional-path",
                    "--extra-search-path",
                    "/my-additional-path/inner",
                ],
            );
            assert_eq!(
                options
                    .settings
                    .prepended_site_packages
                    .iter()
                    .map(|normalized| normalized as &str)
                    .collect::<Vec<_>>(),
                ["/my-additional-path", "/my-additional-path/inner"]
            );
        }
    }

    #[test]
    fn test_typeshed_path() {
        logging_config::setup_logging_for_tests();
        if cfg!(unix) {
            let options = init_options(".", ["--custom-typeshed-dir", "/my-typeshed-path"]);
            assert_eq!(
                &*options.settings.typeshed_path.unwrap() as &str,
                "/my-typeshed-path"
            )
        }
    }

    #[test]
    fn deterministic_cycles() {
        // Related to GH #311
        logging_config::setup_logging_for_tests();
        let test_dir = test_utils::write_files_from_fixture(
            r#"
            [file x.py]
            from y import a
            print(a)

            [file y.py]
            from x import a
            print(a)
            "#,
            false,
        );
        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        // The error should only appear once, not multiple times
        assert_eq!(
            ds,
            [r#"y.py:1: error: Cannot resolve name "a" (possible cyclic definition)  [misc]"#]
        );
    }

    #[test]
    #[cfg(not(target_os = "windows"))]
    fn pth_file_in_site_packages_no_type_check() {
        // From GH #628
        let fixture = format!(
            r#"
            [file venv/bin/python]

            [file venv/pyvenv.cfg]
            include-system-site-packages = false
            version = 3.14.0

            [file venv/lib/python3.12/site-packages/pthfile.pth]
            no_check
            [file venv/lib/python3.12/site-packages/no_check/error.py]
            x: int = "this should not be checked!"

            [file pyproject.toml]

            [file check.py]
            1()
            "#
        );
        let test_dir = test_utils::write_files_from_fixture(&fixture, false);

        let ds = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(ds, [r#"check.py:1: error: "int" not callable  [operator]"#]);
    }

    #[test]
    fn test_avoid_duplicate_outputs() {
        logging_config::setup_logging_for_tests();
        let fixture = r#"
            [file pyproject.toml]
            [tool.mypy]
            files = ["lib/pkg/**/*.py"]
            mypy_path = ["lib"]
            [file lib/pkg/__init__.py]
            [file lib/pkg/m.py]
            import pkg.config
            import pkg.store
            "#;
        let test_dir = test_utils::write_files_from_fixture(fixture, false);
        let result = diagnostics(Cli::parse_from([""]), test_dir.path());
        assert_eq!(
            result,
            [
                "lib/pkg/m.py:1: error: Cannot find implementation or library stub for module named \"pkg.config\"  [import-not-found]",
                "lib/pkg/m.py:2: error: Cannot find implementation or library stub for module named \"pkg.store\"  [import-not-found]",
            ]
        );
    }
}

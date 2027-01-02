# Zuban

This is a normal Rust repository. You have to make sure `cargo fmt --check`,
`cargo test` and `cargo check --all-targets` pass.
You have to use `git clone --recurse-submodules`. Abort if that's not possible.

Never cheat when solving a problem. I always want a perfect solution.

## Quickstart

- If you have to fix an issue, you most likely have to fix files within `crates/zuban_python/src/`.
- If you have to fix language server issues, the crate is `crates/zubanls/src/`

## Testing

- Most tests belong in `zuban_python/tests/mypylike/tests/` for example grep
  for `namespace_star_attributes_should_not_error_no_mypy_compatible`, which
  tests incremental type checking usage.
- If a test needs actual file system access and cannot be reproduced in a
  virtual environment you should probably create a test in `crates/zubanls/tests/slow-tests/`
- Add a comment like "# From GH #271" to the top of the test, so readers know which issue caused it
- Avoid creating additional tests, just try to reproduce the issue and test that.

## Reproducing Crashes

- If you're tasked to reproduce crashes, you should install Zuban `scripts/install-locally.sh --release` and then run `zuban check` to verify the crash. Once you can reproduce the crash you should typically create an MRE (minimum reproducible example) like the tests in `crates/zuban_python/tests/mypylike/tests/imports.test`. Always make sure to add these results as an artifact, so a user can look at them.

use std::borrow::Cow;

use lsp_types::SymbolKind;
use parsa_python_cst::{
    ClassDef, DefiningStmt, FunctionDef, Name as CSTName, NameParent, NodeIndex, Scope, TypeLike,
};
use vfs::{FileIndex, NormalizedPath};

use crate::{
    PositionInfos,
    completion::ScopesIterator,
    database::ParentScope,
    file::{File, FuncNodeRef},
    prelude::*,
    utils::SymbolTable,
};

pub type Range<'a> = (PositionInfos<'a>, PositionInfos<'a>);

#[derive(Debug, Copy, Clone)]
pub enum Name<'db, 'x> {
    TreeName(TreeName<'db>),
    ModuleName(ModuleName<'db>),
    NodeName(NodeName<'db, 'x>),
}

#[derive(Debug)]
pub struct ValueName<'db, 'x> {
    pub(crate) type_: &'x Type,
    pub name: Name<'db, 'x>,
}

impl ValueName<'_, '_> {
    /// This is mostly for testing, you should probably not use this.
    pub fn is_instance(&self) -> bool {
        !matches!(
            self.type_,
            Type::Type(_) | Type::Callable(_) | Type::Module(_) | Type::FunctionOverload(_)
        )
    }
}

impl<'db, 'x> Name<'db, 'x> {
    pub fn name(&self) -> &str {
        match self {
            Name::TreeName(n) => n.cst_name.as_str(),
            Name::ModuleName(n) => n.file.name_and_parent_dir(n.db).0,
            Name::NodeName(n) => n.name,
        }
    }

    pub fn code(&self) -> &str {
        self.file().tree.code()
    }

    pub(crate) fn file(&self) -> &'db PythonFile {
        match self {
            Name::TreeName(TreeName { file, .. })
            | Name::ModuleName(ModuleName { file, .. })
            | Name::NodeName(NodeName {
                node_ref: NodeRef { file, .. },
                ..
            }) => file,
        }
    }

    pub(crate) fn db(&self) -> &'db Database {
        match self {
            Name::TreeName(tree_name) => tree_name.db,
            Name::ModuleName(module_name) => module_name.db,
            Name::NodeName(node_name) => node_name.db,
        }
    }

    pub fn file_uri(&self) -> String {
        self.db().vfs.file_path(self.file().file_index).as_uri()
    }

    pub fn file_path(&self) -> &NormalizedPath {
        match self {
            Name::TreeName(TreeName { db, file, .. })
            | Name::ModuleName(ModuleName { db, file, .. })
            | Name::NodeName(NodeName {
                db,
                node_ref: NodeRef { file, .. },
                ..
            }) => file.file_path(db),
        }
    }

    pub fn path_relative_to_workspace(&self) -> String {
        let db = self.db();
        self.file().file_entry(db).relative_path(&*db.vfs.handler)
    }

    pub fn qualified_name(&self) -> String {
        match self {
            Name::TreeName(n) => {
                let parent_scope = match n.parent_scope {
                    Scope::Module => ParentScope::Module,
                    Scope::Class(class_def) => ParentScope::Class(class_def.index()),
                    Scope::Function(function_def) => ParentScope::Function(function_def.index()),
                    Scope::Lambda(_) => {
                        return ParentScope::qualified_name_for_unreachable_scope(
                            n.db,
                            NodeRef::new(n.file, n.cst_name.index()),
                            n.cst_name.as_code(),
                        );
                    }
                };
                parent_scope.qualified_name(
                    n.db,
                    NodeRef::new(n.file, n.cst_name.index()),
                    n.cst_name.as_code(),
                )
            }
            Name::ModuleName(n) => n.file.qualified_name(n.db),
            Name::NodeName(n) => n.name.to_string(),
        }
    }

    pub fn simple_qualified_name_of_parent_without_file(&self) -> Option<String> {
        match self {
            Name::TreeName(n) => {
                fn qualified(file: &PythonFile, scope: Scope) -> Option<String> {
                    match scope {
                        Scope::Class(class_def) => {
                            let parent_scope = ClassNodeRef::new(file, class_def)
                                .class_storage()
                                .parent_scope;
                            let name = class_def.name().as_code();
                            match parent_scope {
                                ParentScope::Module => Some(name.into()),
                                ParentScope::Function(_) => None,
                                ParentScope::Class(cls_index) => {
                                    let parent = qualified(
                                        file,
                                        Scope::Class(
                                            ClassNodeRef::from_node_index(file, cls_index)
                                                .maybe_class()
                                                .unwrap(),
                                        ),
                                    )?;
                                    Some(format!("{parent}.{name}"))
                                }
                            }
                        }
                        Scope::Function(_) | Scope::Module | Scope::Lambda(_) => None,
                    }
                }
                qualified(n.file, n.parent_scope)
            }
            Name::ModuleName(_) | Name::NodeName(_) => None,
        }
    }

    pub fn qualified_name_of_file(&self) -> String {
        self.file().qualified_name(self.db())
    }

    pub fn is_implementation(&self) -> bool {
        !self.file().is_stub()
    }

    pub fn in_stub(&self) -> bool {
        self.file().is_stub()
    }

    pub fn is_definition(&self) -> bool {
        match self {
            Name::TreeName(n) => n.cst_name.name_def().is_some(),
            Name::ModuleName(_) => true,
            Name::NodeName(_) => false,
        }
    }

    pub fn lsp_kind(&self) -> SymbolKind {
        match self {
            Name::TreeName(tree_name) => tree_name.lsp_kind(),
            Name::ModuleName(_) => SymbolKind::MODULE,
            Name::NodeName(_) => SymbolKind::OBJECT,
        }
    }

    pub fn name_range(&self) -> Range<'db> {
        match self {
            Name::TreeName(n) => (
                n.file.byte_to_position_infos(n.db, n.cst_name.start()),
                n.file.byte_to_position_infos(n.db, n.cst_name.end()),
            ),
            Name::ModuleName(n) => {
                let start_of_file = n.file.byte_to_position_infos(n.db, 0);
                (start_of_file, start_of_file)
            }
            Name::NodeName(name) => {
                let n = name.node_ref;
                let start = n.node_start_position();
                let end = n.node_end_position();
                (
                    n.file.byte_to_position_infos(name.db, start),
                    n.file.byte_to_position_infos(name.db, end),
                )
            }
        }
    }

    pub(crate) fn unique_position(&self) -> (FileIndex, NodeIndex) {
        match self {
            Name::TreeName(n) => (n.file.file_index, n.cst_name.index()),
            Name::ModuleName(n) => (n.file.file_index, 0),
            Name::NodeName(name) => (name.node_ref.file_index(), name.node_ref.node_index),
        }
    }

    // Can e.g. be the full name
    pub fn target_range(&self) -> Range<'_> {
        match self {
            Name::TreeName(n) => {
                if let Some(name_def) = n.cst_name.name_def() {
                    let (start, end) = name_def.definition_range();
                    (
                        n.file.byte_to_position_infos(n.db, start),
                        n.file.byte_to_position_infos(n.db, end),
                    )
                } else {
                    // This should not really happen
                    self.name_range()
                }
            }
            _ => self.name_range(),
        }
    }

    pub fn target_range_code(&self) -> &str {
        let (start, end) = self.target_range();
        start.code_until(end)
    }

    pub(crate) fn goto_non_stub(&self) -> Option<Name<'db, 'x>> {
        match self {
            Name::TreeName(n) => n.goto_non_stub(),
            Name::ModuleName(n) => n.goto_non_stub(),
            Name::NodeName(_) => None,
        }
    }

    pub(crate) fn goto_stub(&self) -> Option<Name<'db, 'x>> {
        match self {
            Name::TreeName(n) => n.goto_stub(),
            Name::ModuleName(n) => n.goto_stub(),
            Name::NodeName(_) => None,
        }
    }

    pub fn origin_kind(&self) -> &'static str {
        match self {
            Name::TreeName(tree_name) => match tree_name.cst_name.parent() {
                NameParent::NameDef(name_def) => match name_def.expect_defining_stmt() {
                    DefiningStmt::FunctionDef(func) => {
                        if func.name_def().index() == name_def.index() {
                            "function"
                        } else {
                            "param"
                        }
                    }
                    DefiningStmt::ClassDef(_) => "class",
                    DefiningStmt::ImportName(_) | DefiningStmt::ImportFromAsName(_) => "import",
                    DefiningStmt::Lambda(_) => "param",
                    DefiningStmt::TypeAlias(_) => "type",
                    _ => "variable",
                },
                NameParent::Kwarg(_) => "param",
                NameParent::ImportFromAsName(_) | NameParent::DottedImportName(_) => "pattern",
                NameParent::KeywordPattern(_) | NameParent::DottedPatternName(_) => "pattern",
                NameParent::FStringConversion(_) => "fstring-conversion",
                _ => "reference",
            },
            Name::ModuleName(_) => "module",
            Name::NodeName(_) => "object",
        }
    }

    pub fn documentation(&self) -> Cow<'db, str> {
        match self {
            Name::TreeName(n) => n.documentation(),
            Name::ModuleName(n) => n.documentation(),
            Name::NodeName(_) => Cow::Borrowed(""),
        }
    }

    pub fn class_symbols(
        &self,
        // It might look very weird why we use this parameter here since we could theoretically
        // access it. This is a simple optimization to avoid recalculating the kind for N symbols.
        for_kind: SymbolKind,
    ) -> Option<impl ExactSizeIterator<Item = NameSymbol<'db>>> {
        debug_assert_eq!(self.lsp_kind(), for_kind);
        if !matches!(for_kind, SymbolKind::CLASS | SymbolKind::ENUM) {
            return None;
        }
        match self {
            Self::TreeName(tree_name) => {
                let cls = tree_name.cst_name.name_def()?.maybe_name_of_class()?;
                let cls_storage = ClassNodeRef::new(tree_name.file, cls).class_storage();
                Some(NameSymbol::symbol_iterator_from_symbol_table(
                    tree_name.db,
                    tree_name.file,
                    Scope::Class(cls),
                    &cls_storage.class_symbol_table,
                ))
            }
            _ => None,
        }
    }
}

pub(crate) fn process_docstring<'db, 'x>(
    file: &'db PythonFile,
    result: Cow<'db, str>,
    goto_non_stub: impl FnOnce() -> Option<Name<'db, 'x>>,
) -> Cow<'db, str> {
    if result.is_empty()
        && file.is_stub()
        && let Some(name) = goto_non_stub()
    {
        debug_assert!(!name.file().is_stub());
        return name.documentation();
    }
    docstr_to_markdown(result)
}

enum FileOrClass<'a> {
    File(&'a PythonFile),
    Class(Class<'a>),
}

impl<'a> FileOrClass<'a> {
    fn lookup(&self, db: &'a Database, name: &str) -> Option<NodeRef<'a>> {
        match self {
            FileOrClass::File(file) => file.lookup_symbol(name),
            FileOrClass::Class(class) => {
                let i_s = &InferenceState::from_class(db, class);
                let LookupResult::GotoName { name, .. } = class.lookup_symbol(i_s, name) else {
                    return None;
                };
                Some(NodeRef::from_link(db, name))
            }
        }
    }
}

fn lookup_parent_scope_in_other_file<'db>(
    db: &'db Database,
    file: &'db PythonFile,
    mut reachable_scopes: ScopesIterator,
) -> Option<FileOrClass<'db>> {
    match reachable_scopes.next()? {
        Scope::Module => Some(FileOrClass::File(file)),
        Scope::Class(c) => {
            let from_parent = lookup_parent_scope_in_other_file(db, file, reachable_scopes)?;
            let cls = from_parent
                .lookup(db, c.name().as_code())?
                .maybe_name_of_class()?;
            Some(FileOrClass::Class(Class::with_self_generics(
                db,
                ClassNodeRef::new(file, cls),
            )))
        }
        Scope::Function(_) | Scope::Lambda(_) => None,
    }
}

#[derive(Debug, Copy, Clone)]
pub struct TreeName<'db> {
    pub(crate) db: &'db Database,
    pub(crate) file: &'db PythonFile,
    pub(crate) parent_scope: Scope<'db>,
    pub(crate) cst_name: CSTName<'db>,
}

impl<'db> TreeName<'db> {
    pub(crate) fn new(
        db: &'db Database,
        file: &'db PythonFile,
        parent_scope: Scope<'db>,
        cst_name: CSTName<'db>,
    ) -> Self {
        Self {
            db,
            cst_name,
            parent_scope,
            file,
        }
    }

    pub(crate) fn with_unknown_parent_scope(
        db: &'db Database,
        file: &'db PythonFile,
        cst_name: CSTName<'db>,
    ) -> Self {
        let mut parent_scope = cst_name.parent_scope();
        // The parent scope of a function/class name is not the respective func/class
        match parent_scope {
            Scope::Class(class_def) => {
                if class_def.name_def().name_index() == cst_name.index() {
                    parent_scope = parent_scope_to_scope(
                        file,
                        ClassNodeRef::new(file, class_def)
                            .class_storage()
                            .parent_scope,
                    )
                }
            }
            Scope::Function(function_def)
                if function_def.name_def().name_index() == cst_name.index() =>
            {
                parent_scope =
                    parent_scope_to_scope(file, FuncNodeRef::new(file, function_def).parent_scope())
            }
            _ => (),
        }
        Self {
            db,
            cst_name,
            parent_scope,
            file,
        }
    }

    fn lsp_kind(&self) -> SymbolKind {
        let Some(name_def) = self.cst_name.name_def() else {
            return SymbolKind::OBJECT;
        };
        match name_def.expect_type() {
            TypeLike::Assignment(_) => match self.parent_scope {
                Scope::Class(_) => SymbolKind::FIELD,
                _ => SymbolKind::VARIABLE,
            },
            TypeLike::ClassDef(_) => SymbolKind::CLASS,
            TypeLike::Function(_) => match self.parent_scope {
                Scope::Class(_) => {
                    if name_def.as_code() == "__init__" {
                        SymbolKind::CONSTRUCTOR
                    } else {
                        SymbolKind::METHOD
                    }
                }
                _ => SymbolKind::FUNCTION,
            },
            TypeLike::TypeAlias(_) => SymbolKind::INTERFACE,
            TypeLike::TypeParam(_) => SymbolKind::TYPE_PARAMETER,
            TypeLike::ImportFromAsName(_)
            | TypeLike::DottedAsName(_)
            | TypeLike::ParamName(_)
            | TypeLike::Other => SymbolKind::VARIABLE,
        }
    }

    pub(crate) fn with_parent_scope(
        db: &'db Database,
        file: &'db PythonFile,
        parent_scope: ParentScope,
        cst_name: CSTName<'db>,
    ) -> Self {
        Self {
            db,
            cst_name,
            parent_scope: parent_scope_to_scope(file, parent_scope),
            file,
        }
    }

    fn goto_helper(&self, to_file: &'db PythonFile) -> Option<Name<'db, 'static>> {
        let db = self.db;
        let result = to_file.ensure_module_symbols_flow_analysis(db);
        debug_assert!(result.is_ok());

        let scopes = ScopesIterator {
            file: self.file,
            only_reachable: true,
            current: Some(self.parent_scope),
        };
        let ref_ = lookup_parent_scope_in_other_file(db, to_file, scopes)?
            .lookup(db, self.cst_name.as_code())?;
        Some(Name::TreeName(TreeName::with_unknown_parent_scope(
            self.db,
            ref_.file,
            ref_.maybe_name()?,
        )))
    }

    pub(crate) fn documentation(&self) -> Cow<'db, str> {
        let doc = self.cst_name.clean_docstring();
        /*
        // If we don't have a result try to lookup the next assignment like
        // foo.__doc__ = "asdf". This is for example the case for typing.Callable
        if result.is_empty()
            && let Some(assignment) = n.cst_name.maybe_assignment_definition_name()
            && let Some(next) = assignment.maybe_next_assignment()
            && let AssignmentContent::Normal(mut targets, right_side) = next.unpack()
            && targets.clone().count() == 1
            && let Some(Target::NameExpression(target, name_def)) = targets.next()
            && name_def.as_code() == "__doc__"
            && let PrimaryTargetOrAtom::Atom(atom) = target.first()
            && atom.as_code() == n.cst_name.as_code()
            && let Some(expr) = right_side.maybe_simple_expression()
            && let Some(strings) = expr.maybe_string()
            && let Some(doc) = strings.clean_docstring()
        {
            return doc;
        }
        */
        let mut doc = process_docstring(self.file, doc, || self.goto_non_stub());
        if let Some(name_def) = self.cst_name.name_def()
            && let Some(cls) = name_def.maybe_name_of_class()
            && let Some(init_index) = ClassNodeRef::new(self.file, cls)
                .class_storage()
                .class_symbol_table
                .lookup_symbol("__init__")
        {
            let init_name = NodeRef::new(self.file, init_index).expect_name();
            let init_doc = docstr_to_markdown(init_name.clean_docstring());
            match (&*doc, &*init_doc) {
                ("", _) => doc = init_doc,
                (_, "") => (),
                _ => {
                    doc += "\n\n";
                    doc += init_doc;
                }
            }
        }
        doc
    }

    pub(crate) fn goto_non_stub(&self) -> Option<Name<'db, 'static>> {
        let file = self.file.normal_file_of_stub_file(self.db)?;
        self.goto_helper(file)
    }

    fn goto_stub(&self) -> Option<Name<'db, 'static>> {
        let file = self.file.stub_file_of_normal_file(self.db)?;
        self.goto_helper(file)
    }
}

fn parent_scope_to_scope(file: &PythonFile, parent_scope: ParentScope) -> Scope<'_> {
    match parent_scope {
        ParentScope::Module => Scope::Module,
        ParentScope::Function(f) => Scope::Function(FunctionDef::by_index(&file.tree, f)),
        ParentScope::Class(c) => Scope::Class(ClassDef::by_index(&file.tree, c)),
    }
}

#[derive(Debug, Copy, Clone)]
pub struct NodeName<'db, 'x> {
    db: &'db Database,
    node_ref: NodeRef<'db>,
    name: &'x str,
}

impl<'db, 'x> NodeName<'db, 'x> {
    pub(crate) fn new(db: &'db Database, node_ref: NodeRef<'db>, name: &'x str) -> Self {
        Self { db, node_ref, name }
    }
}

#[derive(Debug, Copy, Clone)]
pub struct ModuleName<'db> {
    pub(crate) db: &'db Database,
    pub(crate) file: &'db PythonFile,
}

impl<'db> ModuleName<'db> {
    pub(crate) fn documentation(&self) -> Cow<'db, str> {
        let result = self.file.tree.root().clean_docstring();
        process_docstring(self.file, result, || self.goto_non_stub())
    }

    fn goto_non_stub(&self) -> Option<Name<'db, 'static>> {
        let file = self.file.normal_file_of_stub_file(self.db)?;
        Some(Name::ModuleName(ModuleName { db: self.db, file }))
    }

    fn goto_stub(&self) -> Option<Name<'db, 'static>> {
        let file = self.file.stub_file_of_normal_file(self.db)?;
        Some(Name::ModuleName(ModuleName { db: self.db, file }))
    }
}

pub struct NameSymbol<'db> {
    db: &'db Database,
    file: &'db PythonFile,
    parent_scope: Scope<'db>,
    pub symbol: &'db str,
    node_index: NodeIndex,
}

impl<'db> NameSymbol<'db> {
    pub(crate) fn symbol_iterator_from_symbol_table(
        db: &'db Database,
        file: &'db PythonFile,
        parent_scope: Scope<'db>,
        symbol_table: &'db SymbolTable,
    ) -> impl ExactSizeIterator<Item = Self> {
        // It's a bit suboptimal that we always have to sort here. It might be worth exploring if
        // we can simply store the entries in this order and query (like the CPython dict
        // implementation works).
        let mut sorted: Vec<_> = symbol_table.iter().collect();
        sorted.sort_by_key(|(_, node_index)| **node_index);

        sorted.into_iter().map(move |(symbol, &node_index)| Self {
            db,
            file,
            parent_scope,
            symbol,
            node_index,
        })
    }

    pub fn as_name(&self) -> Name<'db, 'static> {
        Name::TreeName(TreeName {
            db: self.db,
            file: self.file,
            parent_scope: self.parent_scope,
            cst_name: NodeRef::new(self.file, self.node_index).expect_name(),
        })
    }
}

fn docstr_to_markdown(s: Cow<str>) -> Cow<str> {
    if !s.contains(">>>") {
        return s;
    }
    let mut out_parts = vec![];
    let mut in_block = false;

    for line in s.split_inclusive('\n') {
        if line.starts_with(">>>") {
            if !in_block {
                out_parts.push("```python\n");
                in_block = true;
            }
        } else if in_block && line.trim().is_empty() {
            out_parts.push("```\n");
            in_block = false;
        }
        out_parts.push(line);
    }

    if in_block {
        if !out_parts.last().unwrap().ends_with('\n') {
            out_parts.push("\n");
        }
        out_parts.push("```\n");
    }
    Cow::Owned(out_parts.join(""))
}

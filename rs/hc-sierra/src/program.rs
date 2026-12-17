//! The section structure of a Sierra program.

/// `type <id> = <long id>;`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    /// Concrete type identifier.
    pub id: String,
    /// Everything right of `=`, verbatim.
    pub long_id: String,
}

/// `libfunc <id> = <generic id><generic args>;`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LibfuncDecl {
    /// Concrete libfunc identifier.
    pub id: String,
    /// Generic libfunc identifier: the key into `libfuncs/<generic id>/`.
    pub generic_id: String,
}

/// `<id>@<entry>(<params>) -> (<rets>);`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionDecl {
    /// Function identifier.
    pub id: String,
    /// Index of the entry statement.
    pub entry: usize,
}

/// A Sierra program split into its sections. Statements are kept verbatim for now.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Program {
    /// Type declarations, in order.
    pub types: Vec<TypeDecl>,
    /// Libfunc declarations, in order.
    pub libfuncs: Vec<LibfuncDecl>,
    /// Statements, in order; index = statement id.
    pub statements: Vec<String>,
    /// Function declarations, in order.
    pub functions: Vec<FunctionDecl>,
}

//! The first module `a` is not there in a normal build, so the constant is 2.
#[cfg(test)]
mod a {
    pub mod c;
    pub mod b {
        pub const X: u8 = 1;
    }
}
mod a {
    pub mod c;
    pub mod b {
        pub const X: u8 = 2;
    }
}

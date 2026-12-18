//! Per-statement successor slices for the AP and gas solvers. The row
//! offsets use declaration order even when a statement has no successors.
use std::ops::Index;

#[derive(Debug)]
pub(crate) struct Edges<T> {
    offsets: Vec<usize>,
    items: Vec<T>,
}

impl<T> Edges<T> {
    pub(crate) fn new(statements: usize) -> Self {
        let mut offsets = Vec::with_capacity(statements + 1);
        offsets.push(0);
        Self { offsets, items: Vec::with_capacity(statements) }
    }

    pub(crate) fn push(&mut self, row: impl IntoIterator<Item = T>) {
        self.items.extend(row);
        self.offsets.push(self.items.len());
    }

    pub(crate) fn all(&self) -> &[T] {
        &self.items
    }

    pub(crate) fn rows(&self) -> impl Iterator<Item = &[T]> {
        self.offsets.windows(2).map(|w| &self.items[w[0]..w[1]])
    }
}

impl<T> Index<usize> for Edges<T> {
    type Output = [T];

    fn index(&self, index: usize) -> &Self::Output {
        &self.items[self.offsets[index]..self.offsets[index + 1]]
    }
}

#[cfg(test)]
mod tests {
    use super::Edges;

    #[test]
    fn preserves_empty_and_wide_rows_in_declaration_order() {
        let mut edges = Edges::new(4);
        edges.push([]);
        edges.push([9, 3, 9]);
        edges.push(0..512);
        edges.push([]);
        let rows: Vec<_> = edges.rows().collect();
        assert_eq!(rows.len(), 4);
        assert_eq!(&edges[1], [9, 3, 9]);
        assert_eq!(edges.all().len(), 515);
        assert_eq!(edges[2][511], 511);
        for (i, row) in rows.into_iter().enumerate() {
            assert_eq!(row, &edges[i]);
        }
    }
}

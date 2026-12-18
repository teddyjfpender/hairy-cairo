//! Per-pass results keyed by Sierra libfunc ID. The common path is a
//! direct index. A valid ID may also be sparse or wider than usize, so
//! the input can never control allocation through its largest ID.

use std::collections::{BTreeMap, btree_map::Entry};

use hc_sierra::LibfuncId;

pub(crate) struct DeclCache<V> {
    dense: Vec<Option<V>>,
    sparse: BTreeMap<LibfuncId, V>,
}

impl<V> DeclCache<V> {
    pub(crate) fn new(declarations: usize) -> Self {
        let mut dense = Vec::with_capacity(declarations);
        dense.resize_with(declarations, || None);
        Self { dense, sparse: BTreeMap::new() }
    }

    pub(crate) fn get_or_try_init<E>(
        &mut self,
        key: LibfuncId,
        build: impl FnOnce() -> Result<V, E>,
    ) -> Result<&V, E> {
        if let Some(slot) = usize::try_from(key.0).ok().and_then(|i| self.dense.get_mut(i)) {
            return Ok(match slot {
                Some(v) => v,
                None => slot.insert(build()?),
            });
        }
        Ok(match self.sparse.entry(key) {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => e.insert(build()?),
        })
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.dense.iter().flatten().chain(self.sparse.values())
    }
}

#[cfg(test)]
mod tests {
    use super::{DeclCache, LibfuncId};

    #[test]
    fn sparse_and_reordered_ids_never_alias_or_grow_the_dense_table() {
        let mut cache = DeclCache::new(4);
        for id in [3, u64::MAX, 0, 4, 1 << 48] {
            assert_eq!(cache.get_or_try_init(LibfuncId(id), || Err("invalid")), Err("invalid"));
            assert_eq!(cache.get_or_try_init(LibfuncId(id), || Ok::<_, &str>(id)), Ok(&id));
        }
        for id in [0, 4, u64::MAX, 3, 1 << 48] {
            assert_eq!(cache.get_or_try_init(LibfuncId(id), || Err("recomputed")), Ok(&id));
        }
        assert_eq!(cache.dense.len(), 4);
        assert_eq!(cache.values().count(), 5);
    }
}

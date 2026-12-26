//! Optional measurements kept outside the ordered effects. Each entered
//! frame has its own VM, even when it calls back into the same contract.
use super::*;

pub(super) fn enabled(fixture: &Value) -> Result<bool> {
    let Some(value) = fixture.get("include_frame_resources") else {
        return Ok(false);
    };
    let on = value
        .as_bool()
        .context("include_frame_resources must be boolean")?;
    ensure!(
        !on || fixture.get("registry").is_some(),
        "include_frame_resources requires a registry"
    );
    Ok(on)
}

pub(super) fn builtins(usage: &ExecutionResources) -> BTreeMap<String, usize> {
    usage
        .builtin_instance_counter
        .iter()
        .filter(|(_, n)| **n != 0)
        .map(|(name, n)| (name.to_string(), *n))
        .collect()
}

fn counters(usage: &ExecutionResources) -> Value {
    json!({"steps": usage.n_steps, "builtins": builtins(usage), "memory_holes": usage.n_memory_holes})
}

pub(super) struct Frame {
    address: Felt,
    selector: Felt,
    measurement: Option<Measurement>,
}

struct Measurement {
    failed: bool,
    exclusive: ExecutionResources,
    inclusive: ExecutionResources,
    children: Vec<Frame>,
}

impl Frame {
    pub(super) fn skipped(address: Felt, selector: Felt) -> Self {
        Self {
            address,
            selector,
            measurement: None,
        }
    }

    pub(super) fn entered(
        request: &Request,
        failed: bool,
        exclusive: ExecutionResources,
        inclusive: &ExecutionResources,
        children: Vec<Self>,
    ) -> Result<Self> {
        let mut total = exclusive.clone();
        for child in &children {
            if let Some(row) = &child.measurement {
                total += &row.inclusive;
            }
        }
        ensure!(
            total == *inclusive,
            "frame resources do not sum to the VM total"
        );
        Ok(Self {
            address: request.address,
            selector: request.selector,
            measurement: Some(Measurement {
                failed,
                exclusive,
                inclusive: total,
                children,
            }),
        })
    }

    // Walk after the transaction has returned. An ancestor can roll back a
    // successful child, and the caller can catch a failed child and commit.
    pub(super) fn append(
        &self,
        call_index: usize,
        path: &mut Vec<usize>,
        parent_committed: bool,
        rows: &mut Vec<Value>,
    ) {
        let measured = self.measurement.as_ref();
        let committed = parent_committed && measured.is_some_and(|row| !row.failed);
        let status = match measured {
            None => "not_entered",
            Some(row) if row.failed => "panic",
            Some(_) => "success",
        };
        rows.push(json!({
            "call_index": call_index, "path": path,
            "address": self.address.to_string(), "selector": self.selector.to_string(),
            "status": status, "committed": committed,
            "exclusive": measured.map(|row| counters(&row.exclusive)),
            "inclusive": measured.map(|row| counters(&row.inclusive)),
        }));
        if let Some(row) = measured {
            for (i, child) in row.children.iter().enumerate() {
                path.push(i);
                child.append(call_index, path, committed, rows);
                path.pop();
            }
        }
    }
}

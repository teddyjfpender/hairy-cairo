// One request per trace. A published bundle still carries production=false.
// Each replay request independently supplies the source, profile and pipeline.
// Profile 222 is the only supported release. Profile 221 names a foreign one.
module publication {
  type Request = { source: int, profile: int, native: bool }
  type Observation = { actionName: str, request: Request, state: str, ok: bool }

  var selected: Request
  var before: Set[str]
  var after: Set[str]
  var obs: Observation
  var publications: int

  action init = {
    nondet native = Set(false,true).oneOf()
    nondet source = Set(0,1).oneOf()
    val base = { source: source, profile: 222, native: native }
    all {
      selected' = base,
      before' = Set("invalid", "withhold"),
      after' = Set("wrongBytes", "wrongValue", "wrongProfile", "wrongPipeline",
                   "overwrite", "partial", "fillPartial", "replay"),
      publications' = 0,
      obs' = { actionName: "candidate", request: base, state: "candidate", ok: false }
    }
  }

  // Sources 2 and 3 have the same mathematical result as 0 and 1 but different bytes.
  pure def requested(r: Request, what: str): Request =
    if (what == "wrongBytes") { ...r, source: r.source+2 }
    else if (what == "wrongValue" or what == "overwrite") { ...r, source: 1-r.source }
    else if (what == "wrongProfile") { ...r, profile: 221 }
    else if (what == "wrongPipeline") { ...r, native: not(r.native) }
    else if (what == "invalid") { ...r, source: 4 }
    else r

  action refuse = {
    nondet reason = before.oneOf()
    all {
      selected' = selected, before' = before.exclude(Set(reason)), after' = after,
      publications' = 0,
      obs' = { actionName: reason, request: requested(selected,reason), state: "withheld", ok: false }
    }
  }

  action publish = all {
    before == Set(), publications == 0,
    selected' = selected, before' = before, after' = after, publications' = 1,
    obs' = { actionName: "publish", request: selected, state: "published", ok: true }
  }

  action probe = {
    nondet what = after.oneOf()
    all {
      publications == 1, selected' = selected, before' = before,
      after' = after.exclude(Set(what)), publications' = publications,
      obs' = { actionName: what, request: requested(selected,what),
               state: "published", ok: what == "replay" }
    }
  }

  action finish = all {
    publications == 1, after == Set(),
    selected' = selected, before' = before, after' = after, publications' = publications,
    obs' = { actionName: "final", request: selected, state: "published", ok: true }
  }

  action step = any { refuse, publish, probe, finish }
  invariant safe = all {
    publications == 0 or publications == 1,
    (obs.state == "published") == (publications == 1),
    obs.ok implies (obs.request == selected and publications == 1),
    (obs.actionName == "partial" or obs.actionName == "fillPartial") implies not(obs.ok),
    obs.state == "published" implies before == Set(),
  }
}

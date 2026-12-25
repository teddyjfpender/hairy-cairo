//! The first call that two runs do not make alike.
//!
//! The search makes up what other contracts answer. If both versions make the same call, they get the
//! same answer. If one of them calls with other arguments, its call is another question, and the search
//! would choose its answer apart from the first one. Everything after that could differ only because of
//! these two answers. So a difference is first tried with one answer for both calls, and the report
//! has the two calls.

use cairo_vm::Felt252;
use serde_json::{Value, json};

use super::host::{Answer, Call, Effect, Input};
use super::run::{Outcome, Run, show_effect};

/// Two different calls at the same place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Parting {
    old: Call,
    new: Call,
}

/// The calls of a run in their order.
fn calls(run: &Run) -> impl Iterator<Item = &Effect> {
    run.effects.iter().filter(|effect| matches!(effect, Effect::Call(..)))
}

/// The first two calls that differ, if both ask for the same kind of answer.
pub(super) fn parting(old: &Run, new: &Run) -> Option<Parting> {
    let mut pairs = calls(old).zip(calls(new)).filter_map(|pair| match pair {
        (Effect::Call(old, _), Effect::Call(new, _)) => Some((old, new)),
        _ => None,
    });
    let (old, new) = pairs.find(|(old, new)| old != new)?;
    (old.kind == new.kind).then(|| Parting { old: old.clone(), new: new.clone() })
}

impl Parting {
    fn answer<'a>(input: &'a Input, call: &Call) -> Option<&'a Answer> {
        input.answers.get(call)
    }

    /// Whether the two calls have different answers.
    pub(super) fn apart(&self, input: &Input) -> bool {
        Self::answer(input, &self.old) != Self::answer(input, &self.new)
    }

    /// Gives the new call the answer of the old one, or the other way round.
    pub(super) fn join(&self, input: &mut Input, from_new: bool) {
        let (from, to) = if from_new { (&self.new, &self.old) } else { (&self.old, &self.new) };
        if let Some(answer) = Self::answer(input, from).cloned() {
            input.answers.insert(to.clone(), answer);
        }
    }

    /// Gives both calls one answer that starts with this value.
    pub(super) fn both(&self, input: &mut Input, value: Felt252) {
        let mut data = Self::answer(input, &self.old).map_or(vec![], |answer| answer.data.clone());
        data.splice(..data.len().min(1), [value]);
        for call in [&self.old, &self.new] {
            input.answers.insert(call.clone(), Answer { fails: false, data: data.clone() });
        }
    }
}

/// The first thing that others see of only one run, for the report. A panic undoes everything, so then only
/// a call counts, because it decided how the run went on.
pub(super) fn first(old: &Run, new: &Run, input: &Input) -> Value {
    let returned = |run: &Run| matches!(run.outcome, Outcome::Returned(..));
    let (mut a, mut b): (Vec<_>, Vec<_>) = if returned(old) && returned(new) {
        (old.effects.iter().collect(), new.effects.iter().collect())
    } else {
        (calls(old).collect(), calls(new).collect())
    };
    let same = a.iter().zip(&b).take_while(|(a, b)| a == b).count();
    let (a, b) = (a.drain(same..).next(), b.drain(same..).next());
    if a.is_none() && b.is_none() {
        return Value::Null;
    }
    let apart = parting(old, new).map(|parting| parting.apart(input));
    json!({ "old": a.map(show_effect), "new": b.map(show_effect), "other_answers": apart })
}

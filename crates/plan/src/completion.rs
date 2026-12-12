//! Completion plans (plan 010): one whole-program plan per verification. On
//! each path a loop settles derived facts from their rules once the facts
//! those rules test are settled, proves constants with H unconstrained,
//! settles designated facts under H, and otherwise branches on a settled
//! derived fact. Free inputs are read, never branched on. A proven rejection
//! ends its arm; every other path settles every derived fact.
use crate::{AtomKey, Expression, Options, Term};
use denotate_check::{CheckError, Domains, GroundAtom, Limits, completion_query as q};
use denotate_ir::{Corpus, SemanticKeys, Semantics, VerificationId};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};
mod flow;
pub use flow::{
    Block, Blocked, Build, End, Event, Execution, Outcome, Plan, Problem, Proof, Refusal, Step,
    TraceDiagnosis, Unsettled, Warning, trace_diagnosis,
};
type Result<T> = std::result::Result<T, CheckError>;

/// A path: the branch outcomes taken, in order.
pub type PathFacts = Vec<(AtomKey, bool)>;

pub struct Planner<'a> {
    corpus: &'a Corpus,
    domains: Domains,
    keys: &'a SemanticKeys,
    verification: VerificationId,
    limits: Limits,
    queries: q::QueryLimits,
}
impl<'a> Planner<'a> {
    pub fn prepare(
        corpus: &'a Corpus,
        domains: &Domains,
        keys: &'a SemanticKeys,
        verification: VerificationId,
        limits: &Limits,
        queries: q::QueryLimits,
    ) -> Result<Self> {
        let v = corpus
            .verification(verification)
            .ok_or(CheckError::InvalidRequest("unknown plan verification"))?;
        if v.options.semantics != Semantics::Completion {
            return Err(CheckError::InvalidRequest(
                "completion planner requires completion semantics",
            ));
        }
        Ok(Self {
            corpus,
            domains: domains.clone(),
            keys,
            verification,
            limits: limits.clone(),
            queries,
        })
    }
}

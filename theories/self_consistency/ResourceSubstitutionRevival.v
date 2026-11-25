(** Naive occurrence-proof substitution can revive rejection, even with the
    SAME literal result type and context. This is an external checker fact. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.SelfConsistency Require Import ResourceTypingAnalysis.
Import ListNotations.
Module ResourceSubstitutionRevival.
Import ResourceTyping.ResourceTyping.
Definition one d := rcons d rnil.
Definition C := arrow rnil ground.
Definition F := arrow(one C)ground.
Definition F' := arrow(one ground)ground.
Definition body : Term nat 2 := app(var fzero)(𝓤 0).
Definition argument : Term nat 1 := var fzero.
Definition source (ann:Term nat 1) : Term nat 1 := app(lam ann body)argument.
Definition target : Term nat 1 := app argument(𝓤 0).
Definition body_proof := rapp(rvar F)(one rconst).
Definition argument_proof := rvar F'.
Definition source_proof := rapp(rabs body_proof)(one argument_proof).
Definition target_proof := rapp argument_proof(one rconst).
Definition common_context := [(0,F')].
Theorem original_beta ann : source ann →ᵝ target.
Proof. change(source ann →ᵝ subst body argument);apply step_beta. Qed.
Theorem source_rejects ann : infer 0 (source ann) source_proof=None.
Proof. reflexivity. Qed.
Theorem target_accepts : infer 0 target target_proof=Some(common_context,ground).
Proof. reflexivity. Qed.
Theorem all_declared_types_formed : TypeForm C /\ TypeForm F /\ TypeForm F'.
Proof. repeat split;apply typeb_exact;reflexivity. Qed.
Theorem source_candidate_false ann : exists e,
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis 0 1 (source ann) source_proof common_context ground e /\ CheckerComparisons.CheckerComparisons.eval e=false.
Proof. eexists;split;[apply ResourceTypingAnalysis.ResourceTypingAnalysis.analysis_exact;reflexivity|reflexivity]. Qed.
Theorem target_candidate_true : exists e,
 ResourceTypingAnalysis.ResourceTypingAnalysis.Analysis 0 1 target target_proof common_context ground e /\ CheckerComparisons.CheckerComparisons.eval e=true.
Proof. eexists;split;[apply ResourceTypingAnalysis.ResourceTypingAnalysis.analysis_exact;reflexivity|reflexivity]. Qed.
End ResourceSubstitutionRevival.
Print Assumptions ResourceSubstitutionRevival.original_beta.
Print Assumptions ResourceSubstitutionRevival.source_rejects.
Print Assumptions ResourceSubstitutionRevival.target_accepts.
Print Assumptions ResourceSubstitutionRevival.all_declared_types_formed.
Print Assumptions ResourceSubstitutionRevival.source_candidate_false.
Print Assumptions ResourceSubstitutionRevival.target_candidate_true.

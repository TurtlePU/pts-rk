(** The stopped interpretation realizes every actual HFinite axiom. Both
    the shared prefix and checked proof conclusion select one diagram
    independently of the given prefix, proof lines and open assignments. *)
From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From ModelChoice Require Virtual.
From RankCountermodel Require Eventual Split Cofinal.
From SelectedModel Require Retest.
From ModelChoice Require Choice.
From TermInstances Require Endpoint.
From LogicalReplay Require Axioms.
From Algebraic Require Admission Domain Selection Lines Prefix Families.
Import ListNotations FirstOrder FunctionalSyntax.

Theorem axioms : Prefix.realizes.
Proof.
 intros n G b xs chosen.
 exact(Families.at_tag G b xs chosen (Axioms.from_report G b xs chosen)
       (TermInstances.Endpoint.at_report G b xs chosen false)
       (TermInstances.Endpoint.at_report G b xs chosen true)).
Qed.
Theorem prefix k : @derives 0 [] (implication Selection.stopped(Prefix.prefix k)).
Proof. exact(Prefix.shared axioms k). Qed.
Theorem from_lines cert p (ok:Theories.check_proof Theories.THFinite cert p=true) :
 @derives 0 [] (implication Selection.stopped(Selection.sentence p)).
Proof. exact(Prefix.checked axioms cert p ok). Qed.
Theorem exercised k : exists K,forall i,K<i->Eventual.dne->
 Split.sat(Cofinal.code i)Split.origin Selection.stopped /\
 Split.sat(Cofinal.code i)Split.origin(Prefix.prefix k).
Proof. exact(Retest.exercised Selection.law (Choice.standard _ _) _ (prefix k)). Qed.
Print Assumptions axioms.
Print Assumptions prefix.
Print Assumptions from_lines.
Print Assumptions exercised.

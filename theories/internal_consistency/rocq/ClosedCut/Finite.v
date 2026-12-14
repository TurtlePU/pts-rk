(** The strengthened selector uses the original score, tie breaking and
    physical output query. Its outer witness names the new boundary. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From ModelChoice Require Virtual Moves Rows Selected Readback.
From ModelSelection Require Search.
From SelectedModel Require Statement.
From Algebraic Require Admission.
From ClosedCut Require Stopped.
Import ListNotations FirstOrder FunctionalSyntax.
Definition assertion {n} (F:stmt) : formula n :=
 existential(conjunction(Virtual.stop Stopped.law(variable fzero))
  (Rows.run(Statement.output Admission.criterion F 18 Search.greatest)(variable fzero)[])).
Lemma assertion_ren {n m} F (f:Fin n->Fin m) : frename f(assertion F)=assertion F.
Proof. unfold assertion;cbn [frename];now rewrite Virtual.stop_ren,Rows.run_ren. Qed.
Theorem publish F (use:forall n G (b:term n) xs,Admission.report G b xs->
     derives G(fm(Selected.registers xs)F)) :
 @derives 0 [] (implication(Virtual.stopped Stopped.law)(assertion F)).
Proof.
 apply implication_intro;eapply existential_elim;[apply hypothesis;now left|].
 rewrite assertion_ren.
 match goal with |-derives (?st::?K) _=>pose proof(hypothesis _ (st::K) st (or_introl eq_refl))as stop end.
 apply(Stopped.select _ _ _ stop). intros m J r inc xs report;rewrite assertion_ren.
 pose proof(Moves.proof _ _ stop _ _ _ inc)as dst;rewrite Virtual.stop_ren in dst.
 apply(existential_intro _ _ _ (trename r(variable fzero)));unfold instantiate;cbn [fsubst];
 rewrite Virtual.stop_sub,Rows.run_sub;apply conjunction_intro;[exact dst|].
 change(derives J(Rows.run(Statement.output Admission.criterion F(S 17)Search.greatest)
     (trename r(variable fzero))[])).
 rewrite <-(Readback.arity _ _ _ _ _ report).
 exact(Statement.at_tuple J _ F _ xs (Readback.chosen _ _ _ _ _ report)(use m J _ xs report)).
Qed.
Print Assumptions publish.

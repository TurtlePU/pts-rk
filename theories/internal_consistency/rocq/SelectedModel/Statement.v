(** Write an assertion on the same unique tuple as the model certificate.
    The queried assertion has no role in the maximization or tie breaking. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Import Rows Choice Selected.
From ModelChoice Require Moves Virtual Readback.
From ModelSelection Require Search.
Import ListNotations FirstOrder FunctionalSyntax.

Fixpoint output (P F:stmt) (k:nat) s : query := match k with
 | 0=>physical F
 | S j=>choose s (completion P j) (output P F j Search.least)
 end.
Lemma write_at {n} G P F (b:term n) xs : forall s past,
 derives G(selected P s b past xs) -> derives G(run(physical F)b(rev xs++past)) ->
 derives G(run(output P F (length xs)s)b past).
Proof.
 induction xs as [|x xs ih];intros s past win truth;[exact truth|].
 apply (put_choose _ _ _ _ _ x);[exact(conjunction_left _ _ _ _ win)|].
 apply ih;[exact(conjunction_right _ _ _ _ win)|].
 cbn [rev] in truth;now rewrite <-app_assoc in truth.
Qed.
Definition at_tuple {n} G P F (b:term n) xs (chosen:derives G(winner P b xs))
 (truth:derives G(fm(registers xs)F)) : derives G(run(output P F(length xs)Search.greatest)b []).
Proof.
 apply(write_at G P F b xs _ [] chosen);unfold physical,run,slot,registers in *;
 now rewrite app_nil_r,rev_involutive.
Qed.
Definition assertion {n} P k F : formula n :=
 existential(conjunction(Virtual.stop(law P k)(variable fzero))
   (run(output P F k Search.greatest)(variable fzero)[])).
Lemma ren_assertion {n m} P k F (r:Fin n->Fin m):
 frename r (assertion P k F)=assertion P k F.
Proof. unfold assertion;cbn [frename];rewrite Virtual.stop_ren,run_ren;reflexivity. Qed.
Lemma publish {n} G P k F (b:term n) (st:derives G(Virtual.stop(law P k)b))
 (data:derives G(run(output P F k Search.greatest)b[])):derives G(assertion P k F).
Proof.
 apply(existential_intro _ _ _ b);unfold instantiate;cbn [fsubst];
 rewrite Virtual.stop_sub,run_sub;exact(conjunction_intro _ _ _ _ st data).
Qed.
(** One deduction under the closed stopping condition; the callback receives
    the physical selection and can use all of its standard prefix estimates. *)
Theorem from_stopped P F i ys
 (seed:forall n G,@derives n G(fm(names(ground_env(i::ys)))P))
 (use:forall n G (b:term n) xs, Readback.report G P (length ys)b xs -> derives G(fm(registers xs)F)) :
 @derives 0 [] (implication(Virtual.stopped(law P (S(length ys))))(assertion P (S(length ys))F)).
Proof.
 apply implication_intro;eapply existential_elim;[apply here_rule|].
 rewrite ren_assertion.
 match goal with |-derives (?st::?K) _=>pose proof(here_rule K st)as stop end.
 apply(Readback.from_numerals _ P _ i ys _ stop (seed _ _)).
 intros m J r inc xs report;rewrite ren_assertion.
 pose proof(Moves.proof _ _ stop _ _ _ inc)as dst;rewrite Virtual.stop_ren in dst.
 apply(publish _ _ _ _ _ dst).
 rewrite <-(Readback.arity _ _ _ _ _ report).
 exact(at_tuple J P F _ xs (Readback.chosen _ _ _ _ _ report) (use m J _ xs report)).
Qed.
Print Assumptions from_stopped.

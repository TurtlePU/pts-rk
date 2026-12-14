(** The ordinal base includes the admitted default value for an unused
    variable. The selected membership and hierarchy coordinates are shared
    with the assignment bank, including under changes of context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From SelectedModel Require Certificate Retest.
From ModelChoice Require Virtual Choice Selected Readback.
From ModelPacking Require Registers.
From ModelQuery Require World Syntax.
From RankCountermodel Require Eventual Endpoint Certificate Split Cofinal.
From Algebraic Require Admission Selection.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Definition world {n} G (xs:list(term n)) := World.W n G (Admission.bank xs).
Definition room {n} G (b:term n) xs (chosen:Admission.report G b xs) k :
 Syntax.room(world G xs)k := fun i _=>Admission.cofinal _ _ _ chosen i.
Lemma base {n} G (b:term n) xs (chosen:Admission.report G b xs) :
 derives G(less_equal zero(Admission.bank xs 0)).
Proof.
 pose proof(proj1(Admission.certificates G b xs chosen))as q.
 pose proof(conjunction_right _ _ _ _ q)as ord.
 exact(conjunction_left _ _ _ _ (conjunction_left _ _ _ _ ord)).
Qed.
Lemma default {n} G (b:term n) xs (chosen:Admission.report G b xs) i :
 derives G(less_equal(C.table xs (20+i))(Admission.bank xs 0)).
Proof.
 unfold C.table,Selected.registers. rewrite nth_overflow.
 - apply(base G b xs chosen).
 - pose proof(Readback.arity _ _ _ _ _ chosen);lia.
Qed.
Lemma checked {n} G (b:term n) xs (chosen:Admission.report G b xs) :
 derives G(fm(C.table xs) C.H.validator).
Proof.
 pose proof(conjunction_left _ _ _ _ (proj1(Admission.certificates G b xs chosen))) as recorded.
 change(derives G(fm(Selected.registers xs)(Registers.later C.geometry)))in recorded.
 rewrite(Registers.formula_at C.geometry n _ (C.table xs) (fun _=>eq_refl))in recorded.
 exact(conjunction_left _ _ _ _ recorded).
Qed.
Theorem exercised :
 exists K,forall k,K<k->Eventual.dne->
 ~Split.sat(Cofinal.code k)Split.origin RankCountermodel.Certificate.translated /\
 Split.sat(Cofinal.code k)Split.origin Selection.stopped /\
 Split.sat(Cofinal.code k)Split.origin(Selection.sentence RankCountermodel.Certificate.claim).
Proof.
 destruct(Retest.exercised Selection.law (Choice.standard _ _) _ Selection.hierarchy)as[K actual].
 exists K;intros k past classical;split;[apply RankCountermodel.Endpoint.fails|now apply actual].
Qed.
Print Assumptions base.
Print Assumptions default.
Print Assumptions checked.
Print Assumptions exercised.

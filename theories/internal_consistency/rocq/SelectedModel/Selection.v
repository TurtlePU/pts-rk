(** The stopped interpretation and the selected fields are independent of
    the requested sentence and the external numeral bound. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From TableHierarchy Require Language.
From ModelChoice Require Virtual Choice Selected Readback Moves.
From ModelPacking Require Registers.
From SelectedModel Require Certificate Statement Retest Arithmetic.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := Certificate.
Definition stopped {n} : formula n := Virtual.stopped C.limit.
Definition sentence {n} p : formula n := Statement.assertion C.check 10
 (Registers.later(TableHierarchy.Language.sentence p)).
Theorem from_report p
 (use:forall n G (b:term n) xs,C.report G b xs ->
    derives G(fm(C.table xs)(TableHierarchy.Language.sentence p))) :
 @derives 0 [] (implication stopped (sentence p)).
Proof.
 unfold stopped,sentence,C.limit.
 refine(Statement.from_stopped C.check (Registers.later(TableHierarchy.Language.sentence p)) 0(C.fields 0) (C.seed 0) _).
 intros n G b xs chosen.
 rewrite (Registers.formula_at _ n _ (C.table xs) (fun _=>eq_refl)).
 exact(use n G b xs chosen).
Qed.
Theorem select {n} G (b:term n) Z (st:derives G(Virtual.stop C.limit b))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall xs,
   C.report J (trename r b)xs ->
   (forall k,derives J(less_equal(numeral k)(Selected.registers xs 0))) ->
   derives J(frename r Z)) : derives G Z.
Proof.
 refine(Readback.from_numerals G C.check b 0(C.fields 0) Z st (C.seed 0 n G) _).
 intros m J r inc xs chosen;apply(use m J r inc xs chosen),(C.cofinal J _ xs chosen).
Qed.
Theorem exact {n} G (a b:term n) xs ys (s:derives G(Virtual.stop C.limit a))
 (t:derives G(Virtual.stop C.limit b))(x:C.report G a xs)(y:C.report G b ys) i :
 derives G(equal(Selected.registers xs i)(Selected.registers ys i)).
Proof. exact(Readback.independent G C.check 9 a b xs ys s t x y i). Qed.
Theorem closed_arithmetic A : In A (Arithmetic.axioms C.limit) ->
 derives [] (implication(Virtual.closed C.limit)A).
Proof. apply Arithmetic.interpreted,Choice.standard. Qed.
Print Assumptions select.
Print Assumptions exact.
Print Assumptions closed_arithmetic.

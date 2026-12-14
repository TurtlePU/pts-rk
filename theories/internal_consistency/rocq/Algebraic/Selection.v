(** The strengthened stop publishes the actual tables once. Its assignment
    capacity grows with the same score that pays the embedded ordinals. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From ModelChoice Require Virtual Choice Selected Readback Moves.
From ModelPacking Require Registers.
From SelectedModel Require Certificate Statement Retest Arithmetic.
From ModelData Require Extensional.
From RankCountermodel Require Certificate.
From TableHierarchy Require Language Endpoint.
From OrdinalTable Require Read Endpoint.
From Algebraic Require Admission.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Module Source := RankCountermodel.Certificate.
Module Lang := TableHierarchy.Language.
Definition law := Choice.law Admission.criterion 18.
Definition stopped {n} : formula n := Virtual.stopped law.
Definition sentence {n} p : formula n := Statement.assertion Admission.criterion 18
 (Registers.later(Lang.sentence p)).
Theorem select {n} G (b:term n) Z (st:derives G(Virtual.stop law b))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall xs,
   Admission.report J (trename r b)xs -> derives J(frename r Z)) : derives G Z.
Proof. exact(Readback.from_numerals G Admission.criterion b 0(Admission.fields 0)Z st(Admission.seed 0 n G)use). Qed.
Theorem unique {n} G (a b:term n) xs ys (s:derives G(Virtual.stop law a))
 (t:derives G(Virtual.stop law b))(x:Admission.report G a xs)(y:Admission.report G b ys) i :
 derives G(equal(Selected.registers xs i)(Selected.registers ys i)).
Proof. exact(Readback.independent G Admission.criterion 17 a b xs ys s t x y i). Qed.
Theorem closed_arithmetic A : In A (Arithmetic.axioms law) ->
 derives [] (implication(Virtual.closed law)A).
Proof. apply Arithmetic.interpreted,Choice.standard. Qed.
Theorem publish p (use:forall n G (b:term n) xs,Admission.report G b xs ->
    derives G(fm(C.table xs)(Lang.sentence p))) :
 @derives 0 [] (implication stopped (sentence p)).
Proof.
 refine(Statement.from_stopped Admission.criterion (Registers.later(Lang.sentence p)) 0(Admission.fields 0)(Admission.seed 0) _).
 intros n G b xs chosen.
 rewrite (Registers.formula_at _ n _ (C.table xs) (fun _=>eq_refl)).
 exact(use n G b xs chosen).
Qed.
Theorem inherited {n} G (b:term n) xs (chosen:Admission.report G b xs) :
 derives G(fm(C.table xs)(Lang.sentence Source.claim)) /\
 derives G(fm(C.table xs)(Lang.sentence Extensional.claim)) /\
 forall i, derives G(fm(C.table xs)(Lang.sentence(OrdinalTable.Endpoint.claim i))).
Proof.
 pose proof(proj1(Admission.certificates G b xs chosen)) as recorded.
 pose proof(conjunction_left _ _ _ _ recorded) as P.
 change(derives G(fm(Selected.registers xs)(Registers.later C.geometry)))in P.
 rewrite (Registers.formula_at C.geometry n _ (C.table xs) (fun _=>eq_refl)) in P.
 split;[apply TableHierarchy.Endpoint.from_checked;exact(conjunction_left _ _ _ _ P)|split].
 - apply Extensional.from_checked;[exact(conjunction_left _ _ _ _ P)|exact(conjunction_right _ _ _ _ P)].
 - intro i;apply (Read.axiom_at G (Selected.registers xs) (C.table xs) i);
    [repeat split;reflexivity|exact(conjunction_right _ _ _ _ recorded)|exact(Admission.cofinal _ _ _ chosen i)].
Qed.
Theorem hierarchy : @derives 0 [] (implication stopped(sentence Source.claim)).
Proof. apply publish;intros n G b xs chosen;exact(proj1(inherited G b xs chosen)). Qed.
Print Assumptions select.
Print Assumptions unique.
Print Assumptions closed_arithmetic.
Print Assumptions inherited.
Print Assumptions hierarchy.

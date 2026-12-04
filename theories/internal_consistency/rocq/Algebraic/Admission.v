(** Admission uses one common membership table for the set axioms, assignments,
    Boolean relations and slices. The ordinal score also bounds variable slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language GroundLogic.
From UniformTarget Require Cut.
From ModelChoice Require Selected Readback Choice Virtual.
From SelectedModel Require Certificate Statement.
From ModelQuery Require Physical.
From ModelData Require Table Slice SliceSeed.
From ModelTruth Require Algebra AlgebraSeed Arrows.
From ModelPacking Require Reflection.
From SelectedBasis Require Standard.
From Algebraic Require Routing.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Definition gates := Both Physical.certificate Slice.validator.
Definition criterion := Both C.check (Routing.route gates).
Definition fields k :=
 let a:=Standard.bank k k in let s:=SliceSeed.standard k (S k) in
 C.fields k ++ [a 1;a 2;a 3;a 4;s 7;s 8;a 13;a 14].
Definition valuation k := Selected.ground_env(k::fields k).
Definition bank {n} (xs:list(term n)) i := Selected.registers xs(Routing.wire i).
Definition report {n} G (b:term n) xs := Readback.report G criterion 17 b xs.
Lemma count k : length(fields k)=17. Proof. reflexivity. Qed.

Local Ltac wires :=
 intros i hit;do 40 (destruct i as [|i];[first [discriminate hit|reflexivity]|]);discriminate hit.
Lemma basis_bounded : Reflection.bounded Physical.basis.
Proof.
 unfold Physical.basis,Physical.layout,Physical.total,Physical.pushed,Physical.copy,
 Physical.atomic,Physical.matching,Physical.digit,Physical.edge,
 Algebra.incidence,Algebra.update,Algebra.equivalent,Uniform.Certificates.row.
 repeat first [apply Reflection.b_all|apply Reflection.b_ex|apply Reflection.b_both|apply Reflection.b_arr|
   apply Reflection.b_eq|apply Reflection.b_le|apply Reflection.b_bot|discriminate].
Defined.
Theorem seed k : proves (valuation k) criterion.
Proof.
 intros n G;apply conjunction_intro.
 - change(derives G(fm(names(valuation k))C.check)).
   rewrite(Cut.fm_free C.check (@names n (valuation k)) (names(C.valuation k)) ltac:(wires)).
   apply C.seed.
 - change(derives G(fm(names(valuation k))(Routing.route gates))).
   rewrite(Routing.read _ n _ (fun i=>names(valuation k)(Routing.wire i)) (fun _=>eq_refl)).
   apply conjunction_intro;[apply conjunction_intro;[|apply conjunction_intro]|].
   + change(derives G(fm (fun i=>names(valuation k)(Routing.wire i)) Algebra.laws)).
     erewrite Cut.fm_free;[exact(AlgebraSeed.ground (Table.top k)(S k)n G)|wires].
   + change(derives G(fm (fun i=>names(valuation k)(Routing.wire i)) Physical.arrows)).
     erewrite Cut.fm_free;[exact(Arrows.ground (Table.top k)(S k)(Standard.bank k k)
       ltac:(intros i fit;do 5 (destruct i as [|i];[reflexivity|]);lia) n G)|wires].
   + change(derives G(fm (fun i=>names(valuation k)(Routing.wire i)) Physical.basis)).
     erewrite Cut.fm_free;[exact(proj1(Reflection.ground _ basis_bounded _)(Standard.basis k k)n G)|wires].
   + change(derives G(fm (fun i=>names(valuation k)(Routing.wire i)) Slice.validator)).
     erewrite Cut.fm_free;[exact(SliceSeed.at_algebra k(S k)n G)|wires].
Qed.
Theorem cofinal {n} G (b:term n) xs (chosen:report G b xs) k :
 derives G(less_equal(numeral k)(bank xs 12)).
Proof. exact(Readback.threshold _ _ _ _ _ chosen k (fields k)(count k)(seed k n G)). Qed.
Theorem certificates {n} G (b:term n) xs (chosen:report G b xs) :
 derives G(fm(Selected.registers xs) C.check) /\
 derives G(fm(bank xs)Physical.certificate) /\ derives G(fm(bank xs)Slice.validator).
Proof.
 pose proof(Readback.checker _ _ _ _ _ chosen) as check.
 split;[exact(conjunction_left _ _ _ _ check)|].
 pose proof(conjunction_right _ _ _ _ check) as alg.
 change(derives G(fm(Selected.registers xs)(Routing.route gates)))in alg.
 rewrite(Routing.read _ n _ (bank xs)(fun _=>eq_refl))in alg.
 split;[exact(conjunction_left _ _ _ _ alg)|exact(conjunction_right _ _ _ _ alg)].
Qed.
Print Assumptions seed.
Print Assumptions cofinal.
Print Assumptions certificates.

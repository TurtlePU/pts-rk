(** One prefix coordinate and nine fields describe the same membership
    relation for hierarchy, extensionality, and the finite ordinal chain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language GroundLogic.
From UniformTarget Require Cut.
From ModelChoice Require Selected Readback Choice Virtual.
From ModelData Require Table Auxiliary HierarchySeed.
From ModelPacking Require Registers Reflection.
From TableHierarchy Require Check.
From OrdinalTable Require Check Raw Seed.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := TableHierarchy.Check.
Definition antisym := H.each [0;1] (H.given [H.sub 0 1;H.sub 1 0] (H.same 0 1)).
Definition geometry := Both H.validator (H.expand antisym).
Definition check := Both (Registers.later geometry) OrdinalTable.Check.validator.
Definition limit := Choice.law check 10.
Definition fields k := map (Auxiliary.fields k) (seq 0 8) ++ [Raw.payload k].
Definition valuation k := Selected.ground_env (k::fields k).
Lemma count k : length(fields k)=9. Proof. reflexivity. Qed.
Lemma physical i : Cut.free i geometry=true -> i<8.
Proof.
 do 27 (destruct i as [|i];[first [intros;lia|discriminate]|]).
 discriminate.
Qed.
Lemma geom_seed k : proves (Auxiliary.fields k) geometry.
Proof.
 apply both;[apply HierarchySeed.checked|].
 apply(proj1(Reflection.ground _ (HierarchySeed.bounded_query antisym) _)).
 apply (proj2(HierarchySeed.read_query k antisym _ (HierarchySeed.seed_ready k))).
 intros a small b fits ab ba.
 change (FiniteCodes.subset a b) in ab;change (FiniteCodes.subset b a) in ba.
 change(a=b);apply Nat.le_antisymm;now apply FiniteCodes.subset_le.
Qed.
Lemma seed k : proves (valuation k) check.
Proof.
 intros n G;apply conjunction_intro.
 - change(derives G(fm(names(valuation k))(Registers.later geometry))).
   rewrite(Registers.formula_at geometry n _ (fun i=>names(valuation k)(S i)) (fun _=>eq_refl)).
   erewrite Cut.fm_free;[exact(geom_seed k n G)|].
   intros i free;apply physical in free.
   do 8 (destruct i as [|i];[reflexivity|]);lia.
 - apply(proj1(Reflection.ground _ OrdinalTable.Check.bounded _)),(Seed.physical k);reflexivity.
Qed.
Definition report {n} G (b:term n) xs := Readback.report G check 9 b xs.
Theorem cofinal {n} G (b:term n) xs (chosen:report G b xs) k :
 derives G(less_equal(numeral k)(Selected.registers xs 0)).
Proof. exact(Readback.threshold _ _ _ _ _ chosen k (fields k)(count k)(seed k n G)). Qed.
Definition table {n} (xs:list(term n)) i := Selected.registers xs(S i).
Theorem facts {n} G (b:term n) xs (chosen:report G b xs) :
 derives G(fm(table xs)H.validator) /\ derives G(fm(table xs)(H.expand antisym)) /\
 derives G(fm(Selected.registers xs)OrdinalTable.Check.validator).
Proof.
 pose proof(Readback.checker _ _ _ _ _ chosen)as recorded.
 pose proof(conjunction_left _ _ _ _ recorded)as P.
 change(derives G(fm(Selected.registers xs)(Registers.later geometry)))in P.
 rewrite (Registers.formula_at geometry _ _ (table xs) (fun _=>eq_refl)) in P.
 split;[exact(conjunction_left _ _ _ _ P)|split];
 [exact(conjunction_right _ _ _ _ P)|exact(conjunction_right _ _ _ _ recorded)].
Qed.
Print Assumptions seed.
Print Assumptions cofinal.
Print Assumptions facts.

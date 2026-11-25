(** Discharge the literal product and lambda Horn matrices using only their
    actual original typing/readback premises and the corresponding IHs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticRelativeInstanceSyntax ArithmeticRememberedInvariant ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyInvariant ArithmeticFusedFutureFamilyInduction ArithmeticFusedFutureFamilySetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderFamily.
Module ArithmeticFusedFutureBinderClauses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily
 ArithmeticFusedFutureFamilyInvariant.ArithmeticFusedFutureFamilyInvariant.
Local Abbreviation up_family:=ArithmeticFusedFutureFrameFamily.lift.
Definition move G K f:=forall X,derives G X->derives K (rename_formula f X).
Definition scope G F T x c:=matrix c (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x::
 ArithmeticBoundedQuantifierBlocks.context (local_count (body c)) (normal_bound (origin F)) G.
Definition shift G F T x c:move G (scope G F T x c) (fun i=>local_count (body c)+i):=fun X H=>under _ _ _ (push (local_count (body c)) (normal_bound (origin F)) G X H).
Definition old G F T x c j op xs (Hj:j<length (recursive c)) (E:nth j (recursive c) Zero=query op xs)
 (C:derives G (candidate F T)):derives (scope G F T x c) (ArithmeticNormalizedFacts.fact (up (local_count (body c)) (normal_table (origin F)))
 (Succ (up (local_count (body c)) (normal_bound (origin F)))) op xs).
Proof. pose proof (shift G F T x c _ C) as R;rewrite candidate_rename in R.
 eapply ArithmeticRememberedInvariant.original_fact;[exact R|].
 exact (recursive_premise _ c (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x j (slot op) xs Hj E (here _ _)).
Defined.
Definition rec_spec G F T x c j k C t A (Hj:j<length (recursive c)) (E:nth j (recursive c) Zero=query Typing [k;C;t;A])
 (R:derives G (candidate F T)):derives (scope G F T x c) (spec (up_family (local_count (body c)) F) k C t A).
Proof. pose proof (shift G F T x c _ R) as S;rewrite candidate_rename in S;eapply extract;[exact S|].
 exact (recursive_premise _ c (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x j (slot Typing) [k;C;t;A] Hj E (here _ _)).
Defined.
Definition outside G F T x c j op xs (Hj:j<length (external c)) (E:nth j (external c) Zero=invoke op xs):
 derives (scope G F T x c) (fact (up (local_count (body c)) (syntax_table (origin F)))
 (Succ (up (local_count (body c)) (syntax_bound (origin F)))) op xs).
Proof. exact (external_premise _ c (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x j op xs Hj E (here _ _)). Defined.
Definition product_fields i:=Var (nth i [2;3;0;6;7;8;9;10;11] 0).
Definition abstraction_fields i:=Var (nth i [2;5;3;7;8;9;10;0;0] 0).
Section Rules.
Variables (G:list formula) (s:ArithmeticFusedFutureFrameEntries.setup) (k0 n0 w e Z T x:term).
Let F:=ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z.
Variables (M:ArithmeticFusedFutureFamilySetup.configured G s k0 n0 w e Z)
 (R:derives G (candidate F T)) (A0:derives G (ArithmeticFusedFutureFamilyInduction.actual F x)).
Definition product_branch:
 branch typing_product G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T
 (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose (m:=shift G F T x typing_product).
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply introduce.
 match goal with |-derives ?K _=>change (derives K (spec (ArithmeticFusedFutureFrameFamily.ren (fun i=>12+i) F)
  (Var 0) (Var 1) (binary TPi (Var 2) (Var 3)) (unary TSort (Var 10)))) end.
 unfold F;rewrite ArithmeticFusedFutureFamilyInstance.family_ren.
 eapply (ArithmeticFusedFutureBinderFamily.spec_of_clause _ (ArithmeticFusedFutureFrameEntries.move_setup (fun i=>12+i) s) (up 12 k0) (up 12 n0) (up 12 w) (up 12 e) (up 12 Z)
  (Var 0) (Var 1) false product_fields (Var 4) (Var 5)).
 - exact (ArithmeticFusedFutureFamilySetup.transport G _ (fun i=>12+i) s k0 n0 w e Z m M).
 - exact (old G F T x typing_product 1 ReadN [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl R).
 - intros i;destruct i.
   + exact (ArithmeticFusedFutureFamilyInduction.head G F T x typing_product A0).
   + apply eq_reflexivity.
   + exact (old G F T x typing_product 0 Typing [Var 0;Var 1;Var 2;unary TSort (Var 6)] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_product 0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl).
   + exact (old G F T x typing_product 2 Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_product 1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl).
   + pose proof (rec_spec G F T x typing_product 0 (Var 0) (Var 1) (Var 2) (unary TSort (Var 6)) ltac:(cbn;lia) eq_refl R) as ih;unfold ArithmeticFusedFutureFrameFamily.lift,F in ih;
     rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih;exact ih.
   + pose proof (rec_spec G F T x typing_product 2 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 3) (unary TSort (Var 8)) ltac:(cbn;lia) eq_refl R) as ih;unfold ArithmeticFusedFutureFrameFamily.lift,F in ih;
     rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih;exact ih.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + exact (outside G F T x typing_product 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl).
   + exact (outside G F T x typing_product 3 Maximum [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl).
Defined.
Definition abstraction_branch:
 branch typing_lambda G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T
 (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose (m:=shift G F T x typing_lambda).
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply introduce.
 match goal with |-derives ?K _=>change (derives K (spec (ArithmeticFusedFutureFrameFamily.ren (fun i=>11+i) F)
  (Var 0) (Var 1) (binary TLam (Var 2) (Var 3)) (binary TPi (Var 4) (Var 5)))) end.
 unfold F;rewrite ArithmeticFusedFutureFamilyInstance.family_ren.
 eapply (ArithmeticFusedFutureBinderFamily.spec_of_clause _ (ArithmeticFusedFutureFrameEntries.move_setup (fun i=>11+i) s) (up 11 k0) (up 11 n0) (up 11 w) (up 11 e) (up 11 Z)
  (Var 0) (Var 1) true abstraction_fields (Var 4) (Var 6)).
 - exact (ArithmeticFusedFutureFamilySetup.transport G _ (fun i=>11+i) s k0 n0 w e Z m M).
 - exact (old G F T x typing_lambda 1 ReadN [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl R).
 - intros i;destruct i.
   + exact (ArithmeticFusedFutureFamilyInduction.head G F T x typing_lambda A0).
   + apply eq_reflexivity.
   + exact (old G F T x typing_lambda 0 Typing [Var 0;Var 1;Var 2;unary TSort (Var 7)] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_lambda 0 Natural [Var 7;Var 8] ltac:(cbn;lia) eq_refl).
   + exact (old G F T x typing_lambda 3 Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 5;unary TSort (Var 9)] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_lambda 1 Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl).
   + pose proof (rec_spec G F T x typing_lambda 0 (Var 0) (Var 1) (Var 2) (unary TSort (Var 7)) ltac:(cbn;lia) eq_refl R) as ih;unfold ArithmeticFusedFutureFrameFamily.lift,F in ih;
     rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih;exact ih.
   + pose proof (rec_spec G F T x typing_lambda 3 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 9)) ltac:(cbn;lia) eq_refl R) as ih;unfold ArithmeticFusedFutureFrameFamily.lift,F in ih;
     rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih;exact ih.
   + exact (old G F T x typing_lambda 5 Typing [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl R).
   + pose proof (rec_spec G F T x typing_lambda 5 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 3) (Var 5) ltac:(cbn;lia) eq_refl R) as ih;unfold ArithmeticFusedFutureFrameFamily.lift,F in ih;
     rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih;exact ih.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
Defined.
End Rules.
End ArithmeticFusedFutureBinderClauses.
Print Assumptions ArithmeticFusedFutureBinderClauses.product_branch.
Print Assumptions ArithmeticFusedFutureBinderClauses.abstraction_branch.

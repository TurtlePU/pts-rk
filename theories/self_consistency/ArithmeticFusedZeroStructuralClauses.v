(** Discharge the three literal critical Horn matrices by opening the
    genuine candidate Typing, ReadN and syntax-table facts at their exact
    positions. The candidate only gives an IH for an actual typing premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticRelativeInstanceSyntax ArithmeticRememberedInvariant ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameInvariant
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroStructuralReadback ArithmeticFusedTypingClosure.
Module ArithmeticFusedZeroStructuralClauses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameInvariant.ArithmeticFusedZeroFrameInvariant
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Definition scope G F T x c:=matrix c (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x::
 ArithmeticBoundedQuantifierBlocks.context (local_count (body c)) (normal_bound (origin F)) G.
Definition shift G F T x c:move G (scope G F T x c) (fun i=>local_count (body c)+i):=raised (local_count (body c)) (normal_bound (origin F)) G _.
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
Definition product_fields (i:nat):=Var (nth i [0;1;2;3;0;0;0;6;7;8;9;10;11;0;0;0;0] 0).
Definition product_branch G F T x (M:ready G F) (P:provider G F) (B:derives G (Le (data F) (box F)))
 (R:derives G (candidate F T)) (A:derives G (ArithmeticFusedZeroFrameInduction.actual F x)):
 branch typing_product G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose (m:=shift G F T x typing_product).
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply ArithmeticFusedZeroFrameInvariant.introduce.
 eapply (ArithmeticFusedZeroStructuralReadback.spec_of_clause _ (up_family 12 F) Product product_fields (Var 4) (Var 5)).
 - exact (ready_at _ _ _ m F M).
 - exact (ArithmeticFusedZeroFrameProvider.next _ _ _ m F P).
 - pose proof (m _ B) as bnd;cbn [rename_formula] in bnd;rewrite data_rename in bnd;exact bnd.
 - exact (old G F T x typing_product 1 ReadN [(Var 0);(Var 2);(Var 5);(Var 4)] ltac:(cbn;lia) eq_refl R).
 - intros i;destruct i.
   + exact (ArithmeticFusedZeroFrameInduction.head G F T x typing_product A).
   + apply eq_reflexivity.
   + exact (old G F T x typing_product 0 Typing [(Var 0);(Var 1);(Var 2);(unary TSort (Var 6))] ltac:(cbn;lia) eq_refl R).
   + exact (old G F T x typing_product 2 Typing [(Succ (Var 0));(binary GExtend (Var 1) (Var 4));(Var 3);(unary TSort (Var 8))] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_product 0 Natural [(Var 6);(Var 7)] ltac:(cbn;lia) eq_refl).
   + exact (outside G F T x typing_product 1 Natural [(Var 8);(Var 9)] ltac:(cbn;lia) eq_refl).
   + exact (rec_spec G F T x typing_product 0 (Var 0) (Var 1) (Var 2) (unary TSort (Var 6)) ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_product 2 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 3) (unary TSort (Var 8)) ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_product 2 Natural [(Var 10);(Var 11)] ltac:(cbn;lia) eq_refl).
   + exact (outside G F T x typing_product 3 Maximum [Succ (Var 7);(Var 9);(Var 11)] ltac:(cbn;lia) eq_refl).
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
Defined.
Definition abstraction_fields (i:nat):=Var (nth i [0;1;2;5;3;0;0;7;8;9;10;0;0;0;0;0;0] 0).
Definition abstraction_branch G F T x (M:ready G F) (P:provider G F) (B:derives G (Le (data F) (box F)))
 (R:derives G (candidate F T)) (A:derives G (ArithmeticFusedZeroFrameInduction.actual F x)):
 branch typing_lambda G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose (m:=shift G F T x typing_lambda).
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply ArithmeticFusedZeroFrameInvariant.introduce.
 eapply (ArithmeticFusedZeroStructuralReadback.spec_of_clause _ (up_family 11 F) Abstraction abstraction_fields (Var 4) (Var 6)).
 - exact (ready_at _ _ _ m F M).
 - exact (ArithmeticFusedZeroFrameProvider.next _ _ _ m F P).
 - pose proof (m _ B) as bnd;cbn [rename_formula] in bnd;rewrite data_rename in bnd;exact bnd.
 - exact (old G F T x typing_lambda 1 ReadN [(Var 0);(Var 2);(Var 6);(Var 4)] ltac:(cbn;lia) eq_refl R).
 - intros i;destruct i.
   + exact (ArithmeticFusedZeroFrameInduction.head G F T x typing_lambda A).
   + apply eq_reflexivity.
   + exact (old G F T x typing_lambda 0 Typing [(Var 0);(Var 1);(Var 2);(unary TSort (Var 7))] ltac:(cbn;lia) eq_refl R).
   + exact (old G F T x typing_lambda 3 Typing [(Succ (Var 0));(binary GExtend (Var 1) (Var 4));(Var 5);(unary TSort (Var 9))] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_lambda 0 Natural [(Var 7);(Var 8)] ltac:(cbn;lia) eq_refl).
   + exact (outside G F T x typing_lambda 1 Natural [(Var 9);(Var 10)] ltac:(cbn;lia) eq_refl).
   + exact (rec_spec G F T x typing_lambda 0 (Var 0) (Var 1) (Var 2) (unary TSort (Var 7)) ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_lambda 3 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 9)) ltac:(cbn;lia) eq_refl R).
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + exact (old G F T x typing_lambda 5 Typing [(Succ (Var 0));(binary GExtend (Var 1) (Var 4));(Var 3);(Var 5)] ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_lambda 5 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 3) (Var 5) ltac:(cbn;lia) eq_refl R).
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
Defined.
Definition application_fields (i:nat):=Var (nth i [0;1;4;5;2;3;6;9;10;11;12;0;0;8;7;14;13] 0).
Definition application_branch G F T x (M:ready G F) (P:provider G F) (B:derives G (Le (data F) (box F)))
 (R:derives G (candidate F T)) (A:derives G (ArithmeticFusedZeroFrameInduction.actual F x)):
 branch typing_application G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose (m:=shift G F T x typing_application).
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply ArithmeticFusedZeroFrameInvariant.introduce.
 eapply (ArithmeticFusedZeroStructuralReadback.spec_of_clause _ (up_family 15 F) Application application_fields (Var 4) (Var 0)).
 - exact (ready_at _ _ _ m F M).
 - exact (ArithmeticFusedZeroFrameProvider.next _ _ _ m F P).
 - pose proof (m _ B) as bnd;cbn [rename_formula] in bnd;rewrite data_rename in bnd;exact bnd.
 - apply eq_reflexivity.
 - intros i;destruct i.
   + exact (ArithmeticFusedZeroFrameInduction.head G F T x typing_application A).
   + apply eq_reflexivity.
   + exact (old G F T x typing_application 3 Typing [(Var 0);(Var 1);(Var 4);(unary TSort (Var 9))] ltac:(cbn;lia) eq_refl R).
   + exact (old G F T x typing_application 4 Typing [(Succ (Var 0));(binary GExtend (Var 1) (Var 4));(Var 5);(unary TSort (Var 11))] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_application 0 Natural [(Var 9);(Var 10)] ltac:(cbn;lia) eq_refl).
   + exact (outside G F T x typing_application 1 Natural [(Var 11);(Var 12)] ltac:(cbn;lia) eq_refl).
   + exact (rec_spec G F T x typing_application 3 (Var 0) (Var 1) (Var 4) (unary TSort (Var 9)) ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_application 4 (Succ (Var 0)) (binary GExtend (Var 1) (Var 4)) (Var 5) (unary TSort (Var 11)) ltac:(cbn;lia) eq_refl R).
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + apply eq_reflexivity.
   + exact (old G F T x typing_application 0 Typing [(Var 0);(Var 1);(Var 2);(binary TPi (Var 4) (Var 5))] ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_application 0 (Var 0) (Var 1) (Var 2) (binary TPi (Var 4) (Var 5)) ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_application 1 (Var 0) (Var 1) (Var 3) (Var 4) ltac:(cbn;lia) eq_refl R).
   + exact (rec_spec G F T x typing_application 5 (Var 0) (Var 1) (Var 6) (unary TSort (Var 11)) ltac:(cbn;lia) eq_refl R).
   + exact (old G F T x typing_application 7 ReadN [(Var 0);(Var 3);(Var 7);(Var 8)] ltac:(cbn;lia) eq_refl R).
   + exact (outside G F T x typing_application 2 Substitute [Zero;(Var 8);(Var 5);(Var 14)] ltac:(cbn;lia) eq_refl).
   + exact (old G F T x typing_application 8 ReadN [(Var 0);(Var 14);(Var 13);(Var 6)] ltac:(cbn;lia) eq_refl R).
   + exact (old G F T x typing_application 6 Normal [(Var 0);(Var 6)] ltac:(cbn;lia) eq_refl R).
Defined.

Definition critical G F T x (M:ready G F) (P:provider G F) (B:derives G (Le (data F) (box F)))
 (R:derives G (candidate F T)) (A:derives G (ArithmeticFusedZeroFrameInduction.actual F x)):
 branches ArithmeticFusedTypingClosure.critical G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T
 (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof. split;[exact (product_branch G F T x M P B R A)|split;[exact (abstraction_branch G F T x M P B R A)|
 split;[exact (application_branch G F T x M P B R A)|exact tt]]]. Defined.
End ArithmeticFusedZeroStructuralClauses.
Print Assumptions ArithmeticFusedZeroStructuralClauses.critical.

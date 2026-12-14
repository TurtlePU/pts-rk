(** Recover the count of an atomic child or an expansion continuation from
    arbitrary accepted measure facts, using literal constructor pruning. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticNormalizedInversion ArithmeticReadbackCostProgram.
Module ArithmeticReadbackCostViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning
 ArithmeticReadbackCostProgram.ArithmeticReadbackCostProgram.
Definition normal_cases tag:=match tag with CVar=>[atomic_rule]|CAbstraction=>[lambda_rule]|CConversion=>[expansion_rule]|_=>[] end.
Definition normal_plan tag : ArithmeticRelativeArgumentPruning.plan (slot true) 0 tag (selected true) (normal_cases tag).
Proof. destruct tag;unfold selected,normal_cases;ArithmeticNormalizedInversion.build_plan. Defined.
Definition invert_normal G tag V T m H d j (HM:derives G (model V T m H))
 (HF:derives G (fact V H true (unary tag d) j)) :
 derives G (program_at (normal_cases tag) V T m H (Succ V) (query true (unary tag d) j)).
Proof.
 eapply ArithmeticRelativeArgumentPruning.prune;[apply normal_plan|reflexivity|].
 eapply ArithmeticRelativeHornCases.prune;[apply selection|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition equal_fact G normal V H d e i j (ED:derives G (Eq d e)) (EJ:derives G (Eq i j))
 (HF:derives G (fact V H normal d i)) : derives G (fact V H normal e j).
Proof. exact (two_equal G H (Succ V) (slot normal) d i e j ED EJ HF). Defined.
Definition atomic_branch G V T m H d j :
 branch atomic_rule G V T m H (Succ V) (query true (unary CVar d) j) (fact V H false d j).
Proof.
 unfold branch,raise;rewrite fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C atomic_rule T m H (Succ V) (slot true) [unary CVar (Var 0);Var 1]
   [unary CVar d;j] 0 eq_refl (here _ _)) as ED;
  pose proof (argument C atomic_rule T m H (Succ V) (slot true) [unary CVar (Var 0);Var 1]
   [unary CVar d;j] 1 eq_refl (here _ _)) as EJ;
  pose proof (recursive_premise C atomic_rule T m H (Succ V) (query true (unary CVar d) j)
   0 (slot false) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HF
 end.
 cbn [nth] in ED.
 unfold up in ED;rewrite unary_rename in ED.
 eapply equal_fact;[eapply second;exact ED|exact EJ|exact HF].
Defined.
Definition atomic G V T m H d j (HM:derives G (model V T m H))
 (HF:derives G (fact V H true (unary CVar d) j)) : derives G (fact V H false d j).
Proof. pose proof (invert_normal G CVar V T m H d j HM HF) as HI.
 eapply run;[|exact HI]. split;[apply atomic_branch|exact tt]. Defined.
Definition continuation V H d j:=BEx j (And (Eq (Succ (Var 0)) (shift_term j))
 (fact (shift_term V) (shift_term H) true (shift_term d) (Var 0))).
Lemma continuation_bounded V H d j : bounded (continuation V H d j).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma continuation_rename V H d j f : rename_formula f (continuation V H d j)=
 continuation (rename_term f V) (rename_term f H) (rename_term f d) (rename_term f j).
Proof. unfold continuation,BEx;cbn [rename_formula rename_term];rewrite fact_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G V H d j i (EJ:derives G (Eq (Succ i) j))
 (HF:derives G (fact V H true d i)) : derives G (continuation V H d j).
Proof.
 apply (ex_intro _ _ i);cbn [inst subst_formula subst_term replace_zero];rewrite fact_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply forget_successor;eapply right_equality;[exact EJ|apply reflexive]|apply and_intro;assumption].
Defined.
Definition expansion_branch G V T m H w d j :
 branch expansion_rule G V T m H (Succ V) (query true (binary CConversion w d) j) (continuation V H d j).
Proof.
 unfold branch,raise;rewrite continuation_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C expansion_rule T m H (Succ V) (slot true) [binary CConversion (Var 0) (Var 1);Succ (Var 2)]
   [binary CConversion w d;j] 0 eq_refl (here _ _)) as ED;
  pose proof (argument C expansion_rule T m H (Succ V) (slot true) [binary CConversion (Var 0) (Var 1);Succ (Var 2)]
   [binary CConversion w d;j] 1 eq_refl (here _ _)) as EJ;
  pose proof (recursive_premise C expansion_rule T m H (Succ V) (query true (binary CConversion w d) j)
   0 (slot true) [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HF
 end.
 cbn [nth] in ED.
 unfold up in ED;rewrite binary_rename in ED.
 eapply introduce;[exact EJ|]. eapply equal_fact;[eapply binary_second;exact ED|apply eq_reflexivity|exact HF].
Defined.
Definition expansion G V T m H w d j (HM:derives G (model V T m H))
 (HF:derives G (fact V H true (binary CConversion w d) j)) : derives G (continuation V H d j).
Proof. pose proof (invert_normal G CConversion V T m H _ j HM HF) as HI.
 eapply run;[|exact HI]. split;[apply expansion_branch|exact tt]. Defined.
End ArithmeticReadbackCostViews.
Print Assumptions ArithmeticReadbackCostViews.atomic.
Print Assumptions ArithmeticReadbackCostViews.expansion.

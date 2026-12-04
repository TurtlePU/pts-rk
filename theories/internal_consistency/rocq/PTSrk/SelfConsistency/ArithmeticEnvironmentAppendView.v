(** Literal append facts expose the output tail and preserve the newest entry; appending empty returns the prefix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticOffsetEnvironmentProgram ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticOrderDeductions.
Module ArithmeticEnvironmentAppendView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticOffsetEnvironmentProgram.ArithmeticOffsetEnvironmentProgram.
Import ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition point T h E I a F X:=And (Eq F (binary GExtend X a)) (appended T h E I X).
Definition result W T E I a F:=BEx W (point (shift_term T) (Succ (shift_term W)) (shift_term E) (shift_term I) (shift_term a) (shift_term F) (Var 0)).
Lemma point_bounded T h E I a F X : bounded (point T h E I a F X).
Proof. apply bounded_and;[constructor|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma result_bounded W T E I a F : bounded (result W T E I a F).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename T h E I a F X f : rename_formula f (point T h E I a F X)=point (rename_term f T) (rename_term f h) (rename_term f E) (rename_term f I) (rename_term f a) (rename_term f F) (rename_term f X).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,appended_rename;reflexivity. Qed.
Lemma point_subst T h E I a F X f : subst_formula f (point T h E I a F X)=point (subst_term f T) (subst_term f h) (subst_term f E) (subst_term f I) (subst_term f a) (subst_term f F) (subst_term f X).
Proof. unfold point;cbn [subst_formula];rewrite appended_subst;reflexivity. Qed.
Lemma result_rename W T E I a F f : rename_formula f (result W T E I a F)=result (rename_term f W) (rename_term f T) (rename_term f E) (rename_term f I) (rename_term f a) (rename_term f F).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G W T E I a F X (HX:derives G (Le X W)) (HE:derives G (Eq F (binary GExtend X a)))
 (HA:derives G (appended T (Succ W) E I X)) : derives G (result W T E I a F).
Proof.
 apply (ex_intro _ _ X);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HX|apply and_intro;assumption].
Defined.
Definition base_rejects_node G W R d T E I a F :
 branch append_base G W R d T (Succ W) (append_query E (binary GExtend I a) F) (result W T E I a F).
Proof.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>pose proof (argument C append_base R d T (Succ W) Lookup
  [Var 0;atom GEmpty;Var 0] [E;binary GExtend I a;F] 1 eq_refl (here _ _)) as H end.
 cbn [nth] in H;unfold binary,up in H;rewrite unary_rename in H.
 eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact H].
Defined.
Definition extension_case G W R d T E I a F :
 branch append_step G W R d T (Succ W) (append_query E (binary GExtend I a) F) (result W T E I a F).
Proof.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C append_step R d T (Succ W) Lookup [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;binary GExtend I a;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C append_step R d T (Succ W) Lookup [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;binary GExtend I a;F] 1 eq_refl (here _ _)) as HI;
  pose proof (argument C append_step R d T (Succ W) Lookup [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;binary GExtend I a;F] 2 eq_refl (here _ _)) as HF;
  pose proof (recursive_premise C append_step R d T (Succ W) (append_query E (binary GExtend I a) F) 0 Lookup [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HP end.
 cbn [nth] in HE,HI,HF;unfold up in HI;rewrite binary_rename in HI.
 eapply introduce.
 - apply under;exact (variable_bound 4 W G 2 ltac:(lia)).
 - eapply ArithmeticEquality.transitivity;[apply symmetry;exact HF|apply binary_equal;[apply eq_reflexivity|eapply binary_second;exact HI]].
 - eapply transport;[|exact HP];split;[exact HE|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition node_view G W R d T E I a F (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (appended T (Succ W) E (binary GExtend I a) F)) : derives G (result W T E I a F).
Proof. eapply append_cases;[|exact HM|exact HF];split;[apply base_rejects_node|split;[apply extension_case|exact tt]]. Defined.
Definition empty_value G W R d T E F (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (appended T (Succ W) E (atom GEmpty) F)) : derives G (Eq F E).
Proof.
 eapply append_cases;[|exact HM|exact HF]. split.
 - unfold branch,raise;cbn [rename_formula].
   match goal with |-derives ?C _=>
    pose proof (argument C append_base R d T (Succ W) Lookup [Var 0;atom GEmpty;Var 0] [E;atom GEmpty;F] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C append_base R d T (Succ W) Lookup [Var 0;atom GEmpty;Var 0] [E;atom GEmpty;F] 2 eq_refl (here _ _)) as HO end.
   eapply ArithmeticEquality.transitivity;[apply symmetry;exact HO|exact HE].
 - split;[|exact tt]. unfold branch;apply false_elim.
   match goal with |-derives ?C _=>pose proof (argument C append_step R d T (Succ W) Lookup
    [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [E;atom GEmpty;F] 1 eq_refl (here _ _)) as H end.
   cbn [nth] in H;unfold up,atom in H;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.numeral_rename in H;unfold binary in H.
   eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|exact H].
Defined.
End ArithmeticEnvironmentAppendView.
Print Assumptions ArithmeticEnvironmentAppendView.node_view.
Print Assumptions ArithmeticEnvironmentAppendView.empty_value.

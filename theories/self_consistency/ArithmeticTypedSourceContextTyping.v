(** Typing is functional across normalized contexts whose in-scope lookups agree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornArguments ArithmeticHornProofs ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingLeafValues ArithmeticOrderDeductions ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTypingFunctionSyntax ArithmeticTypingLambdaValue ArithmeticTypingProductValue ArithmeticTypingApplicationValue ArithmeticDomainDeductions ArithmeticFormulaActions.
From PTSrk.SelfConsistency Require Import ArithmeticStrongInduction ArithmeticTreeDeductions ArithmeticTypingLeafSteps ArithmeticTypingNodeSteps ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceComparisonSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceComparisonValues.
Module ArithmeticTypedSourceContextTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Import ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Import ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHornProofs.ArithmeticHornProofs ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingLeafValues.ArithmeticTypingLeafValues.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax ArithmeticTypingLambdaValue.ArithmeticTypingLambdaValue.
Import ArithmeticTypingProductValue.ArithmeticTypingProductValue ArithmeticTypingApplicationValue.ArithmeticTypingApplicationValue ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticTypingLeafSteps.ArithmeticTypingLeafSteps ArithmeticTypingNodeSteps.ArithmeticTypingNodeSteps.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePrefixAgreement.ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceComparisonSyntax.ArithmeticTypedSourceComparisonSyntax.

Definition retarget G P k l D C E (K:derives G (Eq k l)) (J:derives G (Eq D C)) (AG:derives G (agree P k D E)):derives G (agree P l C E).
Proof.
 pose proof (eq_subst G k l (agree (rename_parameters S P) (Var 0) (shift_term D) (shift_term E))) as X.
 unfold inst in X;rewrite !ArithmeticTypedSourcePrefixAgreement.agree_subst,!parameters_inst,!ArithmeticEquality.instantiate_shift_term in X;apply X in K;[|exact AG].
 pose proof (eq_subst G D C (agree (rename_parameters S P) (shift_term l) (Var 0) (shift_term E))) as Y.
 unfold inst in Y;rewrite !ArithmeticTypedSourcePrefixAgreement.agree_subst,!parameters_inst,!ArithmeticEquality.instantiate_shift_term in Y;exact (Y J K).
Defined.
Section Parameters.
Variable P : ArithmeticHereditaryNormalSetup.parameters.
Local Abbreviation W := (ArithmeticHereditaryNormalSetup.syntax_bound P).
Local Abbreviation R := (ArithmeticHereditaryNormalSetup.syntax_table P).
Local Abbreviation V := (ArithmeticHereditaryNormalSetup.normal_bound P).
Local Abbreviation T := (ArithmeticHereditaryNormalSetup.normal_table P).
Import ArithmeticTypingLeafSteps.ArithmeticTypingLeafSteps.
Definition leaf_step G variable k D E t A B
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HK:derives G (fact T (Succ V) Typing [k;E;t;B])) :
  branch (clause variable) G V R (Succ W) T (Succ V) (query Typing [k;D;t;A]) (Eq A B).
Proof.
  set (m:=locals variable).
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  pose proof (push m V G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push m V G _ AG) as PA;unfold raise in PA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in PA.
  pose proof (push m V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push m V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch;rewrite local_size;fold m;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 0 (head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 1 (head_exact variable) (here _ _)) as HD;
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 2 (head_exact variable) (here _ _)) as HI;
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 3 (head_exact variable) (here _ _)) as HO
  end.
  cbn [arguments nth] in Hscope,HD,HI,HO;rewrite local_size in Hscope,HD,HI,HO;fold m in Hscope,HD,HI,HO.
  match goal with |-derives ?C _=>
    assert (HF:derives C (fact (up m T) (Succ (up m V)) Typing
      [Var 0;up m E;unary (tag variable) (Var 2);up m B]))
      by (eapply transport;[|apply under;exact Hother];
        split;[apply symmetry;exact Hscope|split;[apply eq_reflexivity|
          split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]])
  end.
  match goal with |-derives ?J _=>assert (AC:derives J (agree (up_parameters m P) (Var 0) (Var 1) (up m E))) end.
  { eapply retarget;[apply symmetry;exact Hscope|apply symmetry;exact HD|apply under;exact PA]. }
  eapply transitivity;[apply symmetry;exact HO|].
  destruct variable.
  - eapply (ArithmeticTypedSourceComparisonValues.variable_value (up_parameters m P));[apply under;exact PM|exact AC| | | |exact HF].
    + match goal with |-derives ?C _=>eapply and_left;exact (ArithmeticRelativeHornArguments.tests C typing_variable R (Succ W) T (Succ V) (query Typing [k;D;t;A]) (here _ _)) end.
    + match goal with |-derives ?C _=>exact (external_premise C typing_variable R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?C _=>exact (external_premise C typing_variable R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply sort_value;[apply under;exact Hmodel|exact HF].
Defined.

Import ArithmeticTypingNodeSteps.ArithmeticTypingNodeSteps.
Definition node_step G q k D E t A B
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HP:derives G (before (ArithmeticTypedSourceComparisonSyntax.property P) t))
  (HK:derives G (fact T (Succ V) Typing [k;E;t;B])) :
  branch (clause q) G V R (Succ W) T (Succ V) (query Typing [k;D;t;A]) (Eq A B).
Proof.
  set (m:=locals q).
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  pose proof (push m V G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push m V G _ AG) as PA;unfold raise in PA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in PA.
  pose proof (push m V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push m V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,ArithmeticTypedSourceComparisonSyntax.property_rename in Hprior.
  pose proof (push m V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch;rewrite local_size;fold m;unfold raise;cbn [rename_formula].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 1 (head_exact q) (here _ _)) as HD;
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 2 (head_exact q) (here _ _)) as HI;
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 3 (head_exact q) (here _ _)) as HO
  end.
  cbn [arguments nth] in Hscope,HD,HI,HO;rewrite local_size in Hscope,HD,HI,HO;fold m in Hscope,HD,HI,HO.
  match goal with |-derives ?Ctx _=>
    assert (HF:derives Ctx (fact (up m T) (Succ (up m V)) Typing
      [Var 0;up m E;binary (ArithmeticBinaryConstructors.tag q) (Var 2) (Var 3);up m B]))
      by (eapply transport;[|apply under;exact Hother];
        split;[apply symmetry;exact Hscope|split;[apply eq_reflexivity|
          split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]]);
    assert (HU1:derives Ctx (ArithmeticTypedSourceComparisonSyntax.at_code (up_parameters m P) (Var 2)))
      by (eapply ArithmeticTypedSourceComparisonSyntax.prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]]);
    assert (HU2:derives Ctx (ArithmeticTypedSourceComparisonSyntax.at_code (up_parameters m P) (Var 3)))
      by (eapply ArithmeticTypedSourceComparisonSyntax.prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]])
  end.
  match goal with |-derives ?J _=>assert (AC:derives J (agree (up_parameters m P) (Var 0) (Var 1) (up m E))) end.
  { eapply retarget;[apply symmetry;exact Hscope|apply symmetry;exact HD|apply under;exact PA]. }
  eapply transitivity;[apply symmetry;exact HO|].
  destruct q.
  - eapply (ArithmeticTypedSourceComparisonValues.product_value (up_parameters m P));[apply under;exact PM|exact AC|exact HU1|exact HU2| | | | | | | |exact HF].
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 2 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 3 Maximum [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply (ArithmeticTypedSourceComparisonValues.lambda_value (up_parameters m P));[apply under;exact PM|exact AC|exact HU2| | |exact HF].
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 5 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply (ArithmeticTypedSourceComparisonValues.application_value (up_parameters m P));[apply under;exact PM|exact AC|exact HU1| | | | |exact HF].
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 (slot Typing) [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 7 (slot ReadN) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 8 (slot ReadN) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) end.
Defined.

End Parameters.
Definition point_step G P k D E t A B (M:derives G (conditions P)) (AG:derives G (agree P k D E))
 (H:derives G (before (ArithmeticTypedSourceComparisonSyntax.property P) t)) (X:derives G (typing P k D t A)) (Y:derives G (typing P k E t B)):derives G (Eq A B).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P M)|exact X].
 split;[exact (leaf_step P G false k D E t A B M AG Y)|].
 split;[exact (leaf_step P G true k D E t A B M AG Y)|].
 split;[exact (node_step P G PiNode k D E t A B M AG H Y)|].
 split;[exact (node_step P G LamNode k D E t A B M AG H Y)|].
 split;[exact (node_step P G AppNode k D E t A B M AG H Y)|exact tt].
Defined.
Definition at_step G P t (M:derives G (conditions P)) (H:derives G (before (ArithmeticTypedSourceComparisonSyntax.property P) t)):derives G (ArithmeticTypedSourceComparisonSyntax.at_code P t).
Proof.
 pose proof (push 5 (normal_bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 5 (normal_bound P) G _ H) as HH;unfold raise in HH;rewrite before_rename,ArithmeticTypedSourceComparisonSyntax.property_rename in HH.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply (point_step _ (up_parameters 5 P));[do 3 apply under;exact MM|do 2 apply under;apply here|do 3 apply under;exact HH|apply under,here|apply here].
Defined.
Definition all_contexts G P (M:derives G (conditions P)):derives G (All (ArithmeticTypedSourceComparisonSyntax.property P)).
Proof.
 apply course_of_values;[apply ArithmeticTypedSourceComparisonSyntax.at_bounded|].
 pose proof (renaming _ _ S M) as MM;rewrite conditions_rename in MM.
 apply all_intro,imp_intro;eapply (at_step _ (rename_parameters S P));[apply under;exact MM|].
 rewrite <-ArithmeticTypedSourceComparisonSyntax.past_property;apply here.
Defined.
Theorem unique G P n D E t A B (M:derives G (conditions P)) (AG:derives G (agree P n D E))
 (X:derives G (typing P n D t A)) (Y:derives G (typing P n E t B)):derives G (Eq A B).
Proof. pose proof (all_elim _ _ t (all_contexts G P M)) as H;rewrite ArithmeticTypedSourceComparisonSyntax.property_inst in H;eapply ArithmeticTypedSourceComparisonSyntax.use_at;[exact H|exact AG|exact X|exact Y]. Qed.
End ArithmeticTypedSourceContextTyping.
Print Assumptions ArithmeticTypedSourceContextTyping.unique.

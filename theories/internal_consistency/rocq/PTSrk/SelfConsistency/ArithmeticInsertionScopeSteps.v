(** Literal insertion cases preserve source-dependent envelopes and raw
    context scope. The base table supplies actual facts and declaration bounds;
    recursive parent envelopes are obtained from the induction conclusion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticContextInsertionBounds ArithmeticInsertionScopeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticCallBounds ArithmeticPairDeductions
  ArithmeticInsertionBaseRules ArithmeticContextInsertionCutoff ArithmeticContextSuccessorView ArithmeticContextInsertionScoping
  ArithmeticContextInsertionRules ArithmeticContextInsertionViews ArithmeticInsertionScopeSyntax ArithmeticQuantifierBlocks.
Module ArithmeticInsertionScopeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticInsertionScopeSetup.ArithmeticInsertionScopeSetup.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticContextInsertionViews.ArithmeticContextInsertionViews ArithmeticInsertionScopeSyntax.ArithmeticInsertionScopeSyntax.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.

Definition successor_length G C R n D (H:derives G (fact R (Succ C) Context [n;D])) :
  derives G (Le (Succ n) C).
Proof.
  eapply transitive;[|apply reflects;eapply and_left;exact H].
  eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition base_complete G P n D A (HM:derives G (conditions P))
  (HF:derives G (fact (base_table P) (Succ (aux_bound P)) (slot Wf) [Succ n;binary GExtend D A])) :
  derives G (point P D n Zero (binary GExtend D A)).
Proof.
  pose proof (ArithmeticInsertionBaseRules.properties G _ _ _ _ _ _ n D A (base_certificate G P HM) HF) as HV.
  apply imp_intro,imp_intro,and_intro.
  - apply ArithmeticContextInsertionBounds.base;eapply and_left;relax HV.
  - eapply and_right;eapply and_right;relax HV.
Defined.
Definition lift_complete G P n D k E A B (HM:derives G (conditions P))
  (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (point P (binary GExtend D A) (Succ n) (Succ k) (binary GExtend E B)).
Proof.
  pose proof (source_original G P HM) as MR.
  pose proof (shift_original G P HM) as MS.
  pose proof (context_original G P HM) as MT.
  pose proof (shift_capacity G P HM) as CS.
  pose proof (shift_context_capacity G P HM) as CT.
  pose proof (context_capacity G P HM) as CW.
  pose proof (ArithmeticContextInsertionCutoff.cutoff G _ _ _ _ _ _ n D k E (insertion_model G P HM) HI) as HK.
  apply imp_intro,imp_intro.
  match goal with |-derives ?C _=>
    pose proof (ArithmeticContextSuccessorView.children C _ _ n D A (under _ _ _ (under _ _ _ MR)) (here _ _)) as HD;
    pose proof (use_at C P D n k E (under _ _ _ (under _ _ _ HP)) (under _ _ _ (under _ _ _ HI)) (and_left _ _ _ HD)) as HH
  end.
  eapply (ArithmeticContextInsertionScoping.lift_scoped _ (src_bound P) (src_table P) (shift_bound P) (shift_table P)
    (context_bound P) (context_table P) (src_bound P) n D A E B k).
  - relax MR.
  - relax MS.
  - relax MT.
  - relax CS.
  - relax CT.
  - relax CW.
  - eapply successor_length;apply here.
  - apply reflects;exact (field_bound _ _ _ Context [Succ n;binary GExtend D A] 1 (here _ _)).
  - relax HK.
  - eapply and_right;exact HH.
  - eapply and_left;exact HH.
  - eapply and_right;exact HD.
  - relax HS.
Defined.
Definition from_insertion G P D n k E (HM:derives G (conditions P))
  (HP:derives G (before (property P) D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E)) :
  derives G (point P D n k E).
Proof.
  pose proof (push 3 (insert_bound P) G _ HM) as PM3;unfold raise in PM3;rewrite conditions_rename in PM3.
  pose proof (push 6 (insert_bound P) G _ HM) as PM6;unfold raise in PM6;rewrite conditions_rename in PM6.
  pose proof (push 6 (insert_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  eapply ArithmeticContextInsertionRules.cases;[exact (insertion_model G P HM)|exact HI| |].
  - unfold raise;rewrite point_rename.
    match goal with |-derives ?C _=>
      pose proof (base_argument C (base_table P) (Succ (aux_bound P)) n D k E 0 (here _ _)) as HN;
      pose proof (base_argument C (base_table P) (Succ (aux_bound P)) n D k E 1 (here _ _)) as HD;
      pose proof (base_argument C (base_table P) (Succ (aux_bound P)) n D k E 2 (here _ _)) as HK;
      pose proof (base_argument C (base_table P) (Succ (aux_bound P)) n D k E 3 (here _ _)) as HE
    end.
    cbn [base_arguments nth] in HN,HD,HK,HE.
    eapply fields_equal;[exact HD|exact HN|exact HK|exact HE|].
    eapply (base_complete _ (up_parameters 3 P));[apply under;exact PM3|eapply and_right;apply here].
  - unfold raise;rewrite point_rename.
    match goal with |-derives ?C _=>
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 0 (here _ _)) as HN;
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 1 (here _ _)) as HD;
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 2 (here _ _)) as HK;
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 3 (here _ _)) as HE
    end.
    cbn [lift_arguments nth] in HN,HD,HK,HE.
    eapply fields_equal;[exact HD|exact HN|exact HK|exact HE|].
    eapply (lift_complete _ (up_parameters 6 P)).
    + apply under;exact PM6.
    + eapply prior;[apply under;exact PP|eapply right_equality;[exact HD|apply first_bound]].
    + eapply and_left;eapply and_right;apply here.
    + eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticInsertionScopeSteps.
Print Assumptions ArithmeticInsertionScopeSteps.base_complete.
Print Assumptions ArithmeticInsertionScopeSteps.lift_complete.
Print Assumptions ArithmeticInsertionScopeSteps.from_insertion.

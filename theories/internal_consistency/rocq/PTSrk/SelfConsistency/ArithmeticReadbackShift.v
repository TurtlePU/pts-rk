(** Joint EA insertion theorem for original weak targets and both readback
    relations. Complete induction uses the unchanged original certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticStrongInduction ArithmeticNormalizedFacts ArithmeticReadbackShiftHeads
  ArithmeticWeakShiftBetaStep ArithmeticWeakShiftFunctionStep ArithmeticReadbackShiftLeafSteps ArithmeticReadbackShiftAtomic
  ArithmeticReadbackShiftNodeSteps ArithmeticReadbackShiftExpansionStep.
Module ArithmeticReadbackShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition point_step G q P n k t d v a b (HM:derives G (conditions P))
  (HP:derives G (before (property P) d)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (operation q)) [Succ n;a;d;b]).
Proof.
  pose proof (ArithmeticReadbackShiftHeads.root_head G q P n k t d v a b HM HF HA HB) as HW.
  pose proof (new_scope G q false P n k t d v a HM HK HF HA) as HN.
  pose proof (source_auxiliary G P HM) as MT.
  destruct q;eapply ArithmeticNormalizedFacts.cases;[|exact MT|exact HF| |exact MT|exact HF| |exact MT|exact HF].
  - split;[exact (ArithmeticWeakShiftBetaStep.beta_step G P n k t d v a b HM HK HA HB HW)|].
    split;[exact (ArithmeticWeakShiftFunctionStep.function_step G P n k t d v a b HM HP HK HA HB HW)|exact tt].
  - split;[exact (ArithmeticReadbackShiftAtomic.atomic_step G P n k t d v a b HM HP HK HA HB HW)|].
    split;[exact (ArithmeticReadbackShiftNodeSteps.node_step G LamNode P n k t d v a b HM HP HK HA HB HW)|].
    split;[exact (ArithmeticReadbackShiftExpansionStep.expansion_step G P n k t d v a b HM HP HK HA HB HW)|exact tt].
  - split;[exact (ArithmeticReadbackShiftLeafSteps.leaf_step G false P n k t d v a b HM HN HA HB HW)|].
    split;[exact (ArithmeticReadbackShiftLeafSteps.leaf_step G true P n k t d v a b HM HN HA HB HW)|].
    split;[exact (ArithmeticReadbackShiftNodeSteps.node_step G PiNode P n k t d v a b HM HP HK HA HB HW)|].
    split;[exact (ArithmeticReadbackShiftNodeSteps.node_step G AppNode P n k t d v a b HM HP HK HA HB HW)|exact tt].
Defined.
Definition at_step G q P d (HM:derives G (conditions P))
  (HP:derives G (before (property P) d)) : derives G (one_at q P d).
Proof.
  pose proof (push 6 (shift_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 6 (shift_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro.
  eapply (point_step _ q (up_parameters 6 P));[relax PM|relax PP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_transport G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C
    (before (property (rename_parameters Datatypes.S P)) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P));apply here) end.
  repeat apply and_intro;
    (eapply (at_step _ _ (rename_parameters Datatypes.S P));[apply under;exact PM|exact HP]).
Defined.
Definition readback_transport G q P n k t d v a b (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (operation q)) [Succ n;a;d;b]).
Proof.
  pose proof (all_elim G _ d (all_transport G P HM)) as H;rewrite property_inst in H.
  exact (use_one G q P d n k t v a b (choose G q P d H) (source_shift_bound G P HM) HK HF HA HB).
Defined.
End ArithmeticReadbackShift.
Print Assumptions ArithmeticReadbackShift.all_transport.
Print Assumptions ArithmeticReadbackShift.readback_transport.

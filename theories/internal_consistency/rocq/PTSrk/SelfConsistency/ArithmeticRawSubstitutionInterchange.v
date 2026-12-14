(** Internal EA interchange of simultaneous raw replacement with original single substitution. One bounded source-code induction discharges all recursive premises at actual iterated environments. Finite model and numeric capacity conditions remain explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant ArithmeticRawInterchangeLeafSteps ArithmeticRawInterchangeNodeSteps ArithmeticRawReplacementProgram ArithmeticHornCases ArithmeticIteratedEnvironmentSetup ArithmeticRawReplacementTotalSetup.
Module ArithmeticRawSubstitutionInterchange.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant.ArithmeticRawInterchangeInvariant ArithmeticHornCases.ArithmeticHornCases.
Definition point_step G P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 eapply checker;[|exact (input_model G P HM)|eapply and_left;exact HI|eapply and_right;exact HI].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application] G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (Eq y x)).
 split;[exact (ArithmeticRawInterchangeLeafSteps.sort_step G P t n k B d E F u w s x h y HM HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|].
 split;[exact (ArithmeticRawInterchangeLeafSteps.below_step G P t n k B d E F u w s x h y HM HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|].
 split;[exact (ArithmeticRawInterchangeLeafSteps.selected_step G P t n k B d E F u w s x h y HM HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|].
 split;[exact (ArithmeticRawInterchangeLeafSteps.above_step G P t n k B d E F u w s x h y HM HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|].
 split;[exact (ArithmeticRawInterchangeNodeSteps.node_step G PiNode P t n k B d E F u w s x h y HM HP HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|].
 split;[exact (ArithmeticRawInterchangeNodeSteps.node_step G LamNode P t n k B d E F u w s x h y HM HP HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|].
 split;[exact (ArithmeticRawInterchangeNodeSteps.node_step G AppNode P t n k B d E F u w s x h y HM HP HE HU HS HR HC HF HD HA HV HI HL HJ HW HO)|exact tt].
Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 12 (quantifier_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 12 (quantifier_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 14 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_interchange G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition interchange G P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 pose proof (all_elim G _ t (all_interchange G P HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P t n k B d E F u w s x h y HP HE HU HS HR HC HF HD HA HV HI HL HJ HW HO).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 29
 (let Q:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) in
 let T:=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters Q (Var 11) (Var 10) (Var 9) in
 let P:=RawInterchangeParameters T (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in
 Imp (conditions P) (All (property P))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 29 apply all_intro;apply imp_intro;apply all_interchange;apply here. Defined.

End ArithmeticRawSubstitutionInterchange.

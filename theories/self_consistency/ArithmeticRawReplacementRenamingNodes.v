(** Both raw renaming modes share binder and application proofs. Every child Shift and the lifted environment relation is constructed from the smaller-source invariants and actual raw certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingMode StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion ArithmeticRawReplacementFunctionNodes ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityOperations ArithmeticRawReplacementRenamingSyntax ArithmeticRawReplacementRenamingBase ArithmeticShiftConstructors ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticRawReplacementRenamingNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticRawReplacementFunctionNodes.ArithmeticRawReplacementFunctionNodes ArithmeticRawReplacementRenamingSyntax.ArithmeticRawReplacementRenamingSyntax ArithmeticRawReplacementRenamingBase.ArithmeticRawReplacementRenamingBase ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Section Cutoff.
Variable same : bool.
Local Abbreviation environment := (ArithmeticRawReplacementRenamingMode.environment same).
Local Abbreviation input := (ArithmeticRawReplacementRenamingMode.input same).
Local Abbreviation environment_rename := (ArithmeticRawReplacementRenamingMode.environment_rename same).
Local Abbreviation environment_subst := (ArithmeticRawReplacementRenamingMode.environment_subst same).
Local Abbreviation input_rename := (ArithmeticRawReplacementRenamingMode.input_rename same).
Local Abbreviation input_subst := (ArithmeticRawReplacementRenamingMode.input_subst same).
Local Abbreviation environment_bounded := (ArithmeticRawReplacementRenamingSyntax.environment_bounded same).
Local Abbreviation input_bounded := (ArithmeticRawReplacementRenamingSyntax.input_bounded same).
Local Abbreviation point := (ArithmeticRawReplacementRenamingSyntax.point same).
Local Abbreviation one_at := (ArithmeticRawReplacementRenamingSyntax.one_at same).
Local Abbreviation at_code := (ArithmeticRawReplacementRenamingSyntax.at_code same).
Local Abbreviation property := (ArithmeticRawReplacementRenamingSyntax.property same).
Local Abbreviation point_bounded := (ArithmeticRawReplacementRenamingSyntax.point_bounded same).
Local Abbreviation point_rename := (ArithmeticRawReplacementRenamingSyntax.point_rename same).
Local Abbreviation point_subst := (ArithmeticRawReplacementRenamingSyntax.point_subst same).
Local Abbreviation one_bounded := (ArithmeticRawReplacementRenamingSyntax.one_bounded same).
Local Abbreviation one_rename := (ArithmeticRawReplacementRenamingSyntax.one_rename same).
Local Abbreviation one_subst := (ArithmeticRawReplacementRenamingSyntax.one_subst same).
Local Abbreviation at_bounded := (ArithmeticRawReplacementRenamingSyntax.at_bounded same).
Local Abbreviation at_rename := (ArithmeticRawReplacementRenamingSyntax.at_rename same).
Local Abbreviation at_subst := (ArithmeticRawReplacementRenamingSyntax.at_subst same).
Local Abbreviation property_inst := (ArithmeticRawReplacementRenamingSyntax.property_inst same).
Local Abbreviation property_rename := (ArithmeticRawReplacementRenamingSyntax.property_rename same).
Local Abbreviation past_property := (ArithmeticRawReplacementRenamingSyntax.past_property same).
Local Abbreviation one_use := (ArithmeticRawReplacementRenamingSyntax.one_use same).
Local Abbreviation use_at := (ArithmeticRawReplacementRenamingSyntax.use_at same).
Local Abbreviation prior_value := (ArithmeticRawReplacementRenamingSyntax.prior_value same).
Local Abbreviation environment_lift := (ArithmeticRawReplacementRenamingBase.environment_lift same).

Definition binder_value G P T mode lam n E X a b x y k F c d v
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HA:derives G (at_code P T a)) (HB:derives G (at_code P T b))
 (RA:derives G (replaced P T n E a x))
 (RS:derives G (raw P T ArithmeticRawReplacementProgram.Map [E;X]))
 (RB:derives G (replaced P T (Succ n) (lifted X) b y))
 (BV:derives G (Le (binary (binder_tag lam) x y) (worker_bound P))) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F))
 (HC:derives G (input mode P k a c)) (HD:derives G (input mode P (Succ k) b d))
 (HT:derives G (replaced P T (Succ n) F (binary (binder_tag lam) c d) v)) : derives G (shifted P k (binary (binder_tag lam) x y) v).
Proof.
 pose proof (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (binder_tag lam) c d;v] 3 HT) as BT.
 pose proof (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;lifted X;b;y] 1 RB) as BX;cbn [nth] in BX.
 pose proof (push 7 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 7 (worker_bound P) G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 7 (worker_bound P) G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
 pose proof (push 7 (worker_bound P) G _ RA) as PRA;unfold raise in PRA;rewrite replaced_rename in PRA.
 pose proof (push 7 (worker_bound P) G _ RB) as PRB;unfold raise in PRB;rewrite replaced_rename in PRB;cbn [rename_term] in PRB;rewrite lifted_rename in PRB.
 pose proof (push 7 (worker_bound P) G _ BV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite binary_rename in PV.
 pose proof (push 7 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 7 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 pose proof (push 7 (worker_bound P) G _ HC) as PC;unfold raise in PC;rewrite input_rename in PC.
 pose proof (push 7 (worker_bound P) G _ HD) as PD;unfold raise in PD;rewrite input_rename in PD;cbn [rename_term] in PD.
 pose proof (push 7 (worker_bound P) G _ BT) as PT;unfold raise in PT;cbn [rename_formula] in PT.
 pose proof (push 7 (worker_bound P) G _ RS) as PRS;unfold raise in PRS;rewrite raw_rename in PRS;cbn [List.map] in PRS.
 pose proof (push 7 (worker_bound P) G _ BX) as PX;unfold raise in PX;cbn [rename_formula] in PX;rewrite lifted_rename in PX.
 pose proof (ArithmeticRawReplacementInversion.replace_invert G (binder_tag lam) _ _ _ _ _ (Succ n) F (pair_term c d) v HR HT) as HV.
 rewrite binder_cases in HV;eapply run;[|exact HV];split;[|exact tt].
 unfold branch;rewrite binder_size;unfold raise;rewrite shifted_rename,binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [Succ n;F;binary (binder_tag lam) c d;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [Succ n;F;binary (binder_tag lam) c d;v] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [Succ n;F;binary (binder_tag lam) c d;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [Succ n;F;binary (binder_tag lam) c d;v] 3 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (binder_tag lam) c d;v]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as XA;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (binder_tag lam) c d;v]) 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as XS;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (binder_tag lam) c d;v]) 2 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as XB end.
 rewrite binder_size in EN,EE,ET,EV,XA,XS,XB;
 cbn [nth] in EN,EE,ET,EV;unfold up in ET;rewrite binary_rename in ET.
 pose proof (binary_first _ _ _ _ _ _ ET) as EC;pose proof (binary_second _ _ _ _ _ _ ET) as ED.
 match goal with |-derives ?C _=>
 assert (A2:derives C (replaced (up_parameters 7 P) (up 7 T) (Succ (up 7 n)) (up 7 F) (up 7 c) (Var 4))) by
 (eapply ArithmeticFactTransport.transport;[|exact XA];split;[exact EN|split;[exact EE|split;[exact EC|split;[apply eq_reflexivity|exact tt]]]]);
 assert (S2:derives C (raw (up_parameters 7 P) (up 7 T) ArithmeticRawReplacementProgram.Map [up 7 F;Var 6])) by
 (eapply ArithmeticFactTransport.transport;[|exact XS];split;[exact EE|split;[apply eq_reflexivity|exact tt]]);
 assert (B2:derives C (replaced (up_parameters 7 P) (up 7 T) (Succ (Succ (up 7 n))) (lifted (Var 6)) (up 7 d) (Var 5))) by
 (eapply ArithmeticFactTransport.transport;[|exact XB];split;[apply successor;exact EN|split;[apply eq_reflexivity|split;[exact ED|split;[apply eq_reflexivity|exact tt]]]]);
 pose proof (use_at C mode (up_parameters 7 P) (up 7 T) (up 7 a) (up 7 n) (up 7 E) (up 7 x) (up 7 k) (up 7 F) (up 7 c) (Var 4) (under _ _ _ PA) (under _ _ _ PK) (under _ _ _ PRA) (under _ _ _ PE) (under _ _ _ PC) A2) as UA;
 assert (BK:derives C (Le (Succ (Succ (up 7 k))) (up 7 (worker_bound P)))) by
 (eapply transitive;[apply successor_monotone,successor_monotone;apply under;exact PK|exact (raw_field C (up_parameters 7 P) (up 7 T) ArithmeticRawReplacementProgram.Replace [Succ (Succ (up 7 n));lifted (Var 6);up 7 d;Var 5] 0 B2)]);
 pose proof ((ArithmeticRawReplacementRenamingBase.environment_lift same) C mode (up_parameters 7 P) (up 7 T) (up 7 k) (up 7 E) (up 7 F) (up 7 X) (Var 6)
 (under _ _ _ PM) (under _ _ _ PR) BK (under _ _ _ PX) (raw_field C (up_parameters 7 P) (up 7 T) ArithmeticRawReplacementProgram.Replace [Succ (Succ (up 7 n));lifted (Var 6);up 7 d;Var 5] 1 B2) (under _ _ _ PE) (under _ _ _ PRS) S2) as EL;
 assert (KS:derives C (Le (Succ (up 7 k)) (Succ (up 7 n)))) by (apply successor_monotone;apply under;exact PK);
 pose proof (use_at C mode (up_parameters 7 P) (up 7 T) (up 7 b) (Succ (up 7 n)) (lifted (up 7 X)) (up 7 y) (Succ (up 7 k)) (lifted (Var 6)) (up 7 d) (Var 5) (under _ _ _ PB) KS (under _ _ _ PRB) EL (under _ _ _ PD) B2) as UB;
 assert (BT2:derives C (Le (binary (binder_tag lam) (Var 4) (Var 5)) (up 7 (worker_bound P)))) by
 (eapply left_equality;[apply symmetry;exact EV|apply under;exact PT]) end.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [up 7 k;binary (binder_tag lam) (up 7 x) (up 7 y);binary (binder_tag lam) (Var 4) (Var 5)]);
 [split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]]|].
 destruct lam;[eapply (ArithmeticShiftConstructors.node _ LamNode)|eapply (ArithmeticShiftConstructors.node _ PiNode)];try exact UA;try exact UB.
 - eapply completion_model;apply under;exact PM.
 - eapply (ArithmeticHereditaryNaturalityOperations.shift_bound _ (up_parameters 7 P));[apply under;exact PM|apply forget_successor,forget_successor;exact BK|apply under;exact PV|exact BT2].
 - eapply completion_model;apply under;exact PM.
 - eapply (ArithmeticHereditaryNaturalityOperations.shift_bound _ (up_parameters 7 P));[apply under;exact PM|apply forget_successor,forget_successor;exact BK|apply under;exact PV|exact BT2].
Defined.
Definition application_value G P T mode n E a b x y k F c d v
 (HM:derives G (conditions P)) (HR:derives G (model P T))
 (HA:derives G (at_code P T a)) (HB:derives G (at_code P T b))
 (RA:derives G (replaced P T n E a x))
 (RB:derives G (replaced P T n E b y))
 (BV:derives G (Le (binary (TApp) x y) (worker_bound P))) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F))
 (HC:derives G (input mode P k a c)) (HD:derives G (input mode P k b d))
 (HT:derives G (replaced P T (Succ n) F (binary (TApp) c d) v)) : derives G (shifted P k (binary (TApp) x y) v).
Proof.
 pose proof (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (TApp) c d;v] 3 HT) as BT.
 pose proof (push 6 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 6 (worker_bound P) G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 6 (worker_bound P) G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
 pose proof (push 6 (worker_bound P) G _ RA) as PRA;unfold raise in PRA;rewrite replaced_rename in PRA.
 pose proof (push 6 (worker_bound P) G _ RB) as PRB;unfold raise in PRB;rewrite replaced_rename in PRB;cbn [rename_term] in PRB.
 pose proof (push 6 (worker_bound P) G _ BV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite binary_rename in PV.
 pose proof (push 6 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 6 (worker_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 pose proof (push 6 (worker_bound P) G _ HC) as PC;unfold raise in PC;rewrite input_rename in PC.
 pose proof (push 6 (worker_bound P) G _ HD) as PD;unfold raise in PD;rewrite input_rename in PD;cbn [rename_term] in PD.
 pose proof (push 6 (worker_bound P) G _ BT) as PT;unfold raise in PT;cbn [rename_formula] in PT.
 pose proof (ArithmeticRawReplacementInversion.replace_invert G (TApp) _ _ _ _ _ (Succ n) F (pair_term c d) v HR HT) as HV.
 eapply run;[|exact HV];split;[|exact tt].
 unfold branch;unfold raise;rewrite shifted_rename,binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (TApp) (Var 2) (Var 3);binary (TApp) (Var 4) (Var 5)] [Succ n;F;binary (TApp) c d;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (TApp) (Var 2) (Var 3);binary (TApp) (Var 4) (Var 5)] [Succ n;F;binary (TApp) c d;v] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (TApp) (Var 2) (Var 3);binary (TApp) (Var 4) (Var 5)] [Succ n;F;binary (TApp) c d;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;binary (TApp) (Var 2) (Var 3);binary (TApp) (Var 4) (Var 5)] [Succ n;F;binary (TApp) c d;v] 3 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (TApp) c d;v]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as XA;
 pose proof (recursive_premise C (ArithmeticRawReplacementProgram.application_rule) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [Succ n;F;binary (TApp) c d;v]) 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as XB end.
 cbn [nth] in EN,EE,ET,EV;unfold up in ET;rewrite binary_rename in ET.
 pose proof (binary_first _ _ _ _ _ _ ET) as EC;pose proof (binary_second _ _ _ _ _ _ ET) as ED.
 match goal with |-derives ?C _=>
 assert (A2:derives C (replaced (up_parameters 6 P) (up 6 T) (Succ (up 6 n)) (up 6 F) (up 6 c) (Var 4))) by
 (eapply ArithmeticFactTransport.transport;[|exact XA];split;[exact EN|split;[exact EE|split;[exact EC|split;[apply eq_reflexivity|exact tt]]]]);
 assert (B2:derives C (replaced (up_parameters 6 P) (up 6 T) (Succ (up 6 n)) (up 6 F) (up 6 d) (Var 5))) by
 (eapply ArithmeticFactTransport.transport;[|exact XB];split;[exact EN|split;[exact EE|split;[exact ED|split;[apply eq_reflexivity|exact tt]]]]);
 pose proof (use_at C mode (up_parameters 6 P) (up 6 T) (up 6 a) (up 6 n) (up 6 E) (up 6 x) (up 6 k) (up 6 F) (up 6 c) (Var 4) (under _ _ _ PA) (under _ _ _ PK) (under _ _ _ PRA) (under _ _ _ PE) (under _ _ _ PC) A2) as UA;
 pose proof (use_at C mode (up_parameters 6 P) (up 6 T) (up 6 b) (up 6 n) (up 6 E) (up 6 y) (up 6 k) (up 6 F) (up 6 d) (Var 5) (under _ _ _ PB) (under _ _ _ PK) (under _ _ _ PRB) (under _ _ _ PE) (under _ _ _ PD) B2) as UB;
 assert (BK:derives C (Le (Succ (up 6 k)) (up 6 (worker_bound P)))) by
 (eapply (cutoff C (up_parameters 6 P) (up 6 T) (up 6 n) (up 6 F) (up 6 c) (Var 4) (up 6 k));[apply under;exact PK|exact A2]);
 assert (BT2:derives C (Le (binary (TApp) (Var 4) (Var 5)) (up 6 (worker_bound P)))) by
 (eapply left_equality;[apply symmetry;exact EV|apply under;exact PT]) end.
 eapply (ArithmeticFactTransport.transport _ _ _ Shift [up 6 k;binary (TApp) (up 6 x) (up 6 y);binary (TApp) (Var 4) (Var 5)]);
 [split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]]|].
 eapply (ArithmeticShiftConstructors.node _ AppNode);[|exact UA|exact UB|].
 - eapply completion_model;apply under;exact PM.
 - eapply (ArithmeticHereditaryNaturalityOperations.shift_bound _ (up_parameters 6 P));[apply under;exact PM|apply forget_successor;exact BK|apply under;exact PV|exact BT2].
Defined.

End Cutoff.
End ArithmeticRawReplacementRenamingNodes.

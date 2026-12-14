(** Binder and application uniqueness from the two smaller-source invariants. Binders align their shifted environments using constructed environment functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion ArithmeticRawEnvironmentLaws ArithmeticRawReplacementFunctionSyntax ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticRawReplacementFunctionNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion.ArithmeticRawReplacementInversion ArithmeticRawReplacementFunctionSyntax.ArithmeticRawReplacementFunctionSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition binder_tag (lam:bool):=if lam then TLam else TPi.
Lemma binder_cases lam : replace_cases (binder_tag lam)=[binder_rule lam].
Proof. destruct lam;reflexivity. Qed.
Lemma binder_size lam : local_count (body (binder_rule lam))=7.
Proof. destruct lam;reflexivity. Qed.
Definition binder_value G lam B W R T n E a b x y F v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HA:derives G (at_code W T a)) (HB:derives G (at_code W T b))
 (RA:derives G (fact T (Succ W) Replace [n;E;a;x]))
 (RS:derives G (fact T (Succ W) Map [E;F]))
 (RB:derives G (fact T (Succ W) Replace [Succ n;binary GExtend F (unary TVar (nc 0));b;y]))
 (HF:derives G (fact T (Succ W) Replace [n;E;binary (binder_tag lam) a b;v])) :
 derives G (Eq (binary (binder_tag lam) x y) v).
Proof.
 pose proof (push 7 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 7 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 7 W G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 7 W G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
 pose proof (push 7 W G _ RA) as PRA;unfold raise in PRA;rewrite fact_rename in PRA;cbn [map] in PRA.
 pose proof (push 7 W G _ RS) as PRS;unfold raise in PRS;rewrite fact_rename in PRS;cbn [map] in PRS.
 pose proof (push 7 W G _ RB) as PRB;unfold raise in PRB;rewrite fact_rename in PRB;cbn [map rename_term] in PRB;rewrite binary_rename,unary_rename in PRB;cbn [rename_term] in PRB.
 pose proof (replace_invert G (binder_tag lam) _ _ _ _ _ n E (pair_term a b) v HM HF) as HV.
 rewrite binder_cases in HV;eapply run;[|exact HV];split;[|exact tt].
 unfold branch;rewrite binder_size;unfold raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)]
 [n;E;binary (binder_tag lam) a b;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)]
 [n;E;binary (binder_tag lam) a b;v] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)]
 [n;E;binary (binder_tag lam) a b;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)]
 [n;E;binary (binder_tag lam) a b;v] 3 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise C (binder_rule lam) R (Succ B) T (Succ W)
 (query Replace [n;E;binary (binder_tag lam) a b;v]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as XA;
 pose proof (recursive_premise C (binder_rule lam) R (Succ B) T (Succ W)
 (query Replace [n;E;binary (binder_tag lam) a b;v]) 1 (slot Map) [Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as XS;
 pose proof (recursive_premise C (binder_rule lam) R (Succ B) T (Succ W)
 (query Replace [n;E;binary (binder_tag lam) a b;v]) 2 (slot Replace)
 [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as XB end.
 rewrite binder_size in EN,EE,ET,EV,XA,XS,XB;cbn [nth] in EN,EE,ET,EV.
 unfold up in ET;rewrite binary_rename in ET.
 pose proof (binary_first _ _ _ _ _ _ ET) as EA;pose proof (binary_second _ _ _ _ _ _ ET) as EB.
 match goal with |-derives ?C _=>
 assert (A2:derives C (fact (up 7 T) (Succ (up 7 W)) Replace [up 7 n;up 7 E;up 7 a;Var 4])) by
 (eapply ArithmeticFactTransport.transport;[|exact XA];split;[exact EN|split;[exact EE|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]]);
 pose proof (at_unique C (up 7 W) (up 7 T) (up 7 a) (up 7 n) (up 7 E) (up 7 x) (Var 4) (under _ _ _ PA) (under _ _ _ PRA) A2) as UA;
 assert (S2:derives C (fact (up 7 T) (Succ (up 7 W)) Map [up 7 E;Var 6])) by
 (eapply ArithmeticFactTransport.transport;[|exact XS];split;[exact EE|split;[apply eq_reflexivity|exact tt]]);
 pose proof (ArithmeticRawEnvironmentLaws.shift_unique C (up 7 B) (up 7 W) (up 7 R) (up 7 T)
 (up 7 E) (up 7 F) (Var 6) (under _ _ _ PR) (under _ _ _ PM) (under _ _ _ PRS) S2) as US;
 assert (B2:derives C (fact (up 7 T) (Succ (up 7 W)) Replace
 [Succ (up 7 n);binary GExtend (up 7 F) (unary TVar (nc 0));up 7 b;Var 5])) by
 (eapply ArithmeticFactTransport.transport;[|exact XB];split;[apply successor;exact EN|split;[apply binary_equal;[apply symmetry;exact US|apply eq_reflexivity]|split;[exact EB|split;[apply eq_reflexivity|exact tt]]]]);
 pose proof (at_unique C (up 7 W) (up 7 T) (up 7 b) (Succ (up 7 n)) (binary GExtend (up 7 F) (unary TVar (nc 0))) (up 7 y) (Var 5) (under _ _ _ PB) (under _ _ _ PRB) B2) as UB end.
 eapply transitivity;[apply binary_equal;[exact UA|exact UB]|exact EV].
Defined.
Definition application_value G W R d T n E f u x y v
 (HM:derives G (model W R d T (Succ W)))
 (HA:derives G (at_code W T f)) (HB:derives G (at_code W T u))
 (RA:derives G (fact T (Succ W) Replace [n;E;f;x]))
 (RB:derives G (fact T (Succ W) Replace [n;E;u;y]))
 (HF:derives G (fact T (Succ W) Replace [n;E;binary TApp f u;v])) : derives G (Eq (binary TApp x y) v).
Proof.
 pose proof (push 6 W G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 6 W G _ HB) as PB;unfold raise in PB;rewrite at_rename in PB.
 pose proof (push 6 W G _ RA) as PRA;unfold raise in PRA;rewrite fact_rename in PRA;cbn [map] in PRA.
 pose proof (push 6 W G _ RB) as PRB;unfold raise in PRB;rewrite fact_rename in PRB;cbn [map] in PRB.
 eapply run;[|exact (replace_invert G TApp _ _ _ _ _ n E (pair_term f u) v HM HF)];split;[|exact tt].
 unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C application_rule R d T (Succ W) (slot Replace)
 [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;binary TApp f u;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C application_rule R d T (Succ W) (slot Replace)
 [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;binary TApp f u;v] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C application_rule R d T (Succ W) (slot Replace)
 [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;binary TApp f u;v] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C application_rule R d T (Succ W) (slot Replace)
 [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;binary TApp f u;v] 3 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise C application_rule R d T (Succ W) (query Replace [n;E;binary TApp f u;v])
 0 (slot Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as XA;
 pose proof (recursive_premise C application_rule R d T (Succ W) (query Replace [n;E;binary TApp f u;v])
 1 (slot Replace) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as XB end.
 cbn [nth] in EN,EE,ET,EV;unfold up in ET;rewrite binary_rename in ET.
 pose proof (binary_first _ _ _ _ _ _ ET) as EA;pose proof (binary_second _ _ _ _ _ _ ET) as EB.
 match goal with |-derives ?C _=>
 assert (A2:derives C (fact (up 6 T) (Succ (up 6 W)) Replace [up 6 n;up 6 E;up 6 f;Var 4])) by
 (eapply ArithmeticFactTransport.transport;[|exact XA];split;[exact EN|split;[exact EE|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]]);
 assert (B2:derives C (fact (up 6 T) (Succ (up 6 W)) Replace [up 6 n;up 6 E;up 6 u;Var 5])) by
 (eapply ArithmeticFactTransport.transport;[|exact XB];split;[exact EN|split;[exact EE|split;[exact EB|split;[apply eq_reflexivity|exact tt]]]]);
 pose proof (at_unique C (up 6 W) (up 6 T) (up 6 f) (up 6 n) (up 6 E) (up 6 x) (Var 4) (under _ _ _ PA) (under _ _ _ PRA) A2) as UA;
 pose proof (at_unique C (up 6 W) (up 6 T) (up 6 u) (up 6 n) (up 6 E) (up 6 y) (Var 5) (under _ _ _ PB) (under _ _ _ PRB) B2) as UB end.
 eapply transitivity;[apply binary_equal;[exact UA|exact UB]|exact EV].
Defined.

End ArithmeticRawReplacementFunctionNodes.

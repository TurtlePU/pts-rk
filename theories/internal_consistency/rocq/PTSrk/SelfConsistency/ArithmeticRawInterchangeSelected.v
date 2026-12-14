(** The selected variable survives binder lifting in one fixed lookup model. Reconstruct the actual lookup using its head bound and retain the original numeral certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawReplacementTotalSetup ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticRawReplacementProgram ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupShift ArithmeticEnvironmentLookupShiftConstruction ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticIndexBump ArithmeticNumericConstructors.
Module ArithmeticRawInterchangeSelected.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Definition environment_bound P:=ArithmeticRawReplacementTotalSetup.environment_bound (total P).
Definition lookup_model G P (HM:derives G (conditions P)) : derives G
 (ArithmeticHereditaryFacts.model (lookup_bound P) (syntax_table P) (Succ (bound P)) (lookup_table P) (Succ (lookup_bound P))).
Proof. exact (ArithmeticHereditaryNaturalitySetup.lookup_model G _ (naturality_conditions G P HM)). Defined.
Definition lookup_capacity G P (HM:derives G (conditions P)) : derives G
 (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (bound P)) (lookup_bound P)).
Proof. exact (ArithmeticHereditaryNaturalitySetup.lookup_capacity G _ (naturality_conditions G P HM)). Defined.
Definition head_bound G P E i v (BE:derives G (Le E (environment_bound P)))
 (BI:derives G (Le i (environment_bound P))) (BV:derives G (Le v (environment_bound P))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;i;v]) (bound P)).
Proof.
 eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;
 [exact BE|exact BI|exact BV|exact (ArithmeticRawReplacementTotalSetup.lookup_cover G (total P))].
Defined.
Definition extension_lookup G P d D v (HM:derives G (conditions P))
 (HG:derives G (ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvGet [D;d;v]))
 (BX:derives G (Le (lifted D) (environment_bound P)))
 (BD:derives G (Le (Succ d) (environment_bound P))) :
 derives G (old P ArithmeticHereditaryProgram.EnvGet [lifted D;Succ d;v]).
Proof.
 assert (XX:derives G (Le D (environment_bound P))) by (eapply transitive;[apply forget_successor,first_bound|exact BX]).
 assert (VV:derives G (Le v (environment_bound P))) by
 (eapply transitive;[apply forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound G _ _ _ _ D d v (lookup_model G P HM) HG)|exact XX]).
 eapply ArithmeticHereditaryConstructors.get_successor;[exact (worker_model G P HM)| |exact (head_bound G P (lifted D) (Succ d) v BX BD VV)].
 eapply ArithmeticEnvironmentLookupReconstruction.reconstruct;
 [exact (lookup_model G P HM)|exact (worker_model G P HM)|exact HG|].
 exact (head_bound G P D d v XX (forget_successor G d _ BD) VV).
Defined.
Definition from_index G P d D v a j
 (HG:derives G (old P ArithmeticHereditaryProgram.EnvGet [lifted D;Succ d;v]))
 (HE:derives G (Eq v (unary TVar a)))
 (HN:derives G (target P Natural [a;j]))
 (HB:derives G (ArithmeticIndexBump.bump Zero d j)) : derives G (selected P (Succ d) (lifted D)).
Proof.
 pose proof (ArithmeticIndexBump.above_value G Zero d j (ArithmeticOrderDeductions.zero G d) HB) as EQ.
 eapply (select G P (Succ d) (lifted D) a).
 - eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact EQ|exact tt]].
 - eapply transport;[|exact HG];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]].
Defined.
Definition from_value G P d D a v (HM:derives G (conditions P))
 (HN:derives G (target P Natural [a;d]))
 (HV:derives G (syntax P Shift [Zero;unary TVar a;v]))
 (HG:derives G (ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvGet [D;d;v]))
 (BX:derives G (Le (lifted D) (environment_bound P)))
 (BD:derives G (Le (Succ d) (environment_bound P))) : derives G (selected P (Succ d) (lifted D)).
Proof.
 pose proof (extension_lookup G P d D v HM HG BX BD) as HE.
 pose proof (push 2 (completion_bound P) G _ HE) as PE;unfold raise in PE;rewrite old_rename in PE;cbn [map rename_term] in PE;rewrite lifted_rename in PE.
 pose proof (ArithmeticShiftIndexView.variable_view G (completion_bound P) (completion_table P) Zero a d v (completion_model G P HM) HN
 (export G P Shift [Zero;unary TVar a;v] HM HV)) as HH.
 unfold ArithmeticShiftIndexViewSyntax.result in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH].
 unfold raise;rewrite selected_rename;cbn [rename_term];rewrite lifted_rename.
 eapply from_index;[relax PE|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition selected_lift_value G P d F D a (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [F;D]))
 (HN:derives G (target P Natural [a;d]))
 (HG:derives G (old P ArithmeticHereditaryProgram.EnvGet [F;d;unary TVar a]))
 (BX:derives G (Le (lifted D) (environment_bound P)))
 (BD:derives G (Le (Succ d) (environment_bound P))) : derives G (selected P (Succ d) (lifted D)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite target_rename in PN;cbn [map] in PN.
 pose proof (renaming _ _ Datatypes.S BX) as PX;cbn [rename_formula] in PX;rewrite lifted_rename in PX.
 pose proof (renaming _ _ Datatypes.S BD) as PD;cbn [rename_formula rename_term] in PD.
 eapply ex_elim;[exact (ArithmeticEnvironmentLookupShift.lookup_transport G (bound P) (syntax_table P) (Succ (bound P)) (worker_table P) (lookup_bound P) (lookup_table P)
 F D d (unary TVar a) (worker_model G P HM) (lookup_model G P HM) (lookup_capacity G P HM) (map_fact G P F D HM HF) HG)|].
 unfold shift_formula;rewrite selected_rename;cbn [rename_term];rewrite lifted_rename.
 eapply from_value;[relax PM|relax PN|eapply and_right;eapply and_right;apply here|eapply and_left;eapply and_right;apply here|relax PX|relax PD].
Defined.
Definition selected_lift G P d F D (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [F;D]))
 (HS:derives G (selected P d F))
 (BX:derives G (Le (lifted D) (environment_bound P)))
 (BD:derives G (Le (Succ d) (environment_bound P))) : derives G (selected P (Succ d) (lifted D)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite raw_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ Datatypes.S BX) as PX;cbn [rename_formula] in PX;rewrite lifted_rename in PX.
 pose proof (renaming _ _ Datatypes.S BD) as PD;cbn [rename_formula rename_term] in PD.
 eapply ex_elim;[exact HS|].
 unfold shift_formula;rewrite selected_rename;cbn [rename_term];rewrite lifted_rename.
 eapply selected_lift_value;[relax PM|relax PF|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|relax PX|relax PD].
Defined.
Definition base G P D (HM:derives G (conditions P))
 (BX:derives G (Le (lifted D) (environment_bound P))) : derives G (selected P Zero (lifted D)).
Proof.
 eapply (select G P Zero (lifted D) Zero).
 - eapply ArithmeticNumericConstructors.zero;[exact (completion_model G P HM)|exact (ArithmeticHereditaryNaturalitySetup.zero_guard G _ (naturality_conditions G P HM))].
 - eapply ArithmeticHereditaryConstructors.get_zero;[exact (worker_model G P HM)|].
   eapply head_bound;[exact BX|apply ArithmeticOrderDeductions.zero|eapply transitive;[apply forget_successor,second_bound|exact BX]].
Defined.

End ArithmeticRawInterchangeSelected.

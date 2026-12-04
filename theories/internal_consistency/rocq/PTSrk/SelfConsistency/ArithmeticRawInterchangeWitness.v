(** Construct the shifted replacement witness required under a binder. Existing totality supplies a candidate; equal-cutoff renaming and original Shift functionality identify it with the actual target witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalTransport ArithmeticRawReplacementTotality ArithmeticRawIteratedEnvironment ArithmeticRawReplacementProgram ArithmeticRawReplacementRenaming ArithmeticShiftFunctionality.
Module ArithmeticRawInterchangeWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Definition next_total G P d n k B E D u (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B)) (HR:derives G (represented P d B E))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HU:derives G (source P (Succ (Add k d)) u)) :
 derives G (ArithmeticRawReplacementTotalSyntax.certificate (total P) (Succ (Add k d)) (Succ (Add n d)) (lifted D) u).
Proof.
 assert (BD:derives G (Le (Succ d) (ArithmeticRawReplacementTotalSetup.source_bound (total P)))) by
 (eapply transitive;[apply successor_monotone,extend_left|exact (ArithmeticRawReplacementTotalUse.source_field G (total P) (Succ (Add k d)) u 0 HU)]).
 pose proof (ArithmeticRawIteratedEnvironment.advance G (total P) d n k B E D (total_conditions G P HM) BD HE HR HF) as HN.
 eapply (ArithmeticRawReplacementTotalTransport.contexts_equal G (total P) (Add k (Succ d)) (Add n (Succ d)) (lifted D) u);
 [apply arithmetic,addition_successor|apply arithmetic,addition_successor|].
 eapply ArithmeticRawReplacementTotality.at_offset;[exact (total_conditions G P HM)|exact HE| |eapply and_left;exact HN|].
 - eapply transport;[|exact HU];split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|eapply and_right;exact HN].
   split;[apply symmetry;apply arithmetic,addition_successor|split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition shifted_value G P n E D u w v z z' (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HU:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;w]))
 (HI:derives G (target P Shift [Zero;u;v]))
 (HO:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;v;z]))
 (HW:derives G (target P Shift [Zero;w;z'])) :
 derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;v;z']).
Proof.
 assert (HA:derives G (aligned P Zero E (lifted D))) by
 (eapply map_zero;[exact HM|exact HF|exact (raw_field G P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;v;z] 1 HO)]).
 pose proof (ArithmeticRawReplacementRenaming.replacement_naturality true G true (naturality P) (raw_table P)
 u n E w Zero (lifted D) v z (naturality_conditions G P HM) (raw_model G P HM) (ArithmeticOrderDeductions.zero G n) HU HA HI HO) as HS.
 pose proof (ArithmeticShiftFunctionality.shift_unique G (completion_bound P) (completion_table P) Zero w z z' (completion_model G P HM) HS HW) as EQ.
 eapply transport;[|exact HO].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]]].
Defined.
Definition replacement_lift G P d n k B E D u w v z (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B)) (HR:derives G (represented P d B E))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HU:derives G (source P (Succ (Add k d)) v))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HI:derives G (input P Shift [Zero;u;v]))
 (HT:derives G (target P Shift [Zero;w;z])) :
 derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);lifted D;v;z]).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite raw_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ Datatypes.S HW) as PW;rewrite raw_rename in PW;cbn [map rename_term] in PW.
 pose proof (renaming _ _ Datatypes.S (input_target G P Shift [Zero;u;v] HM HI)) as PI;rewrite target_rename in PI;cbn [map rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite target_rename in PT;cbn [map rename_term] in PT.
 eapply ex_elim;[exact (next_total G P d n k B E D v HM HE HR HF HU)|].
 unfold shift_formula;rewrite raw_rename;cbn [map rename_term];rewrite lifted_rename.
 eapply shifted_value;[relax PM|relax PF|relax PW|relax PI| |relax PT].
 eapply and_left;eapply and_right;eapply and_right;apply here.
Defined.
Definition binder_replacement G P d n k B E D u w v z (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B)) (HR:derives G (represented P d B E))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HU:derives G (source P (Add k d) u))
 (HN:derives G (Le (Succ (Add k d)) (input_bound P)))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HI:derives G (input P Shift [Zero;u;v]))
 (HT:derives G (target P Shift [Zero;w;z])) :
 derives G (And (source P (Succ (Add k d)) v)
 (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);lifted D;v;z])).
Proof.
 pose proof (scope_shift G P (Add k d) u v HM HU HI HN) as HS.
 apply and_intro;[exact HS|exact (replacement_lift G P d n k B E D u w v z HM HE HR HF HS HW HI HT)].
Defined.

End ArithmeticRawInterchangeWitness.

(** Discharge the complete recursive binder obligation using actual maps, original source scope, constructed shifted replacement and the persistent selected lookup. Both environments remain fixed iterated lifts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant ArithmeticRawInterchangeWitness ArithmeticRawInterchangeSelected ArithmeticRawReplacementTotalSetup ArithmeticRawIteratedEnvironment ArithmeticRawReplacementProgram ArithmeticRawReplacementRenamingBase.
Module ArithmeticRawInterchangeBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant.ArithmeticRawInterchangeInvariant.
Definition state P n k B d E F:=And (represented P d B E)
 (And (env_scoped P (Add n d) (Add k d) E)
 (And (represented P (Succ d) B F)
 (And (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F)
 (And (aligned P d E F) (selected P d F))))).
Definition advance G P n k B d E F D Q (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B))
 (HR:derives G (represented P d B E)) (HF:derives G (represented P (Succ d) B F))
 (HA:derives G (aligned P d E F)) (HV:derives G (selected P d F))
 (HD:derives G (Le (Succ (Succ d)) (input_bound P)))
 (HMapE:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HMapF:derives G (raw P ArithmeticRawReplacementProgram.Map [F;Q])) :
 derives G (state P n k B (Succ d) (lifted D) (lifted Q)).
Proof.
 assert (B2:derives G (Le (Succ (Succ d)) (ArithmeticRawReplacementTotalSetup.source_bound (total P)))) by
 (eapply transitive;[exact HD|exact (ArithmeticRawInterchangeSetup.input_cover G P HM)]).
 pose proof (ArithmeticRawIteratedEnvironment.advance G (total P) d n k B E D (total_conditions G P HM)
 (forget_successor G (Succ d) _ B2) HE HR HMapE) as LE.
 pose proof (ArithmeticRawIteratedEnvironment.advance G (total P) (Succ d) n k B F Q (total_conditions G P HM) B2 HE HF HMapF) as LF.
 assert (SE:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) (lifted D))) by (eapply and_right;exact LE).
 assert (SF:derives G (env_scoped P (Succ (Add n (Succ d))) (Succ (Add k (Succ d))) (lifted Q))) by (eapply and_right;exact LF).
 assert (AB:derives G (Le (Succ (Succ d)) (bound P))) by (eapply transitive;[exact HD|exact (input_raw_cover G P HM)]).
 pose proof (ArithmeticRawReplacementRenamingBase.environment_lift true G true (naturality P) (raw_table P) d E F D Q
 (naturality_conditions G P HM) (raw_model G P HM) AB
 (env_raw_field G P _ _ _ 2 SE) (env_raw_field G P _ _ _ 2 SF) HA HMapE HMapF) as AL.
 assert (DB:derives G (Le (Succ d) (ArithmeticRawInterchangeSelected.environment_bound P))) by
 (eapply transitive;[apply successor_monotone,extend_left|exact (env_field G P _ _ _ 0 SE)]).
 pose proof (ArithmeticRawInterchangeSelected.selected_lift G P d F Q HM HMapF HV (env_field G P _ _ _ 2 SF) DB) as SL.
 apply and_intro;[eapply and_left;exact LE|].
 apply and_intro.
 - eapply transport;[|exact SE];split;[apply symmetry;apply arithmetic,addition_successor|split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
 - apply and_intro;[eapply and_left;exact LF|apply and_intro;[exact SF|apply and_intro;assumption]].
Defined.
Definition body G P n k B d E F D Q u w ub wb b sb xb hb yb
 (HM:derives G (conditions P)) (HP:derives G (at_code P b))
 (HE:derives G (base_scoped P n k B)) (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Succ (Add k d));b]))
 (HR:derives G (represented P d B E)) (HF:derives G (represented P (Succ d) B F))
 (HA:derives G (aligned P d E F)) (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [Succ d;ub;b;sb]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);lifted D;sb;xb]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Succ (Add n d));lifted Q;b;hb]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [Succ d;wb;hb;yb]))
 (HMapE:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HMapF:derives G (raw P ArithmeticRawReplacementProgram.Map [F;Q]))
 (HShiftU:derives G (input P Shift [Zero;u;ub]))
 (HShiftW:derives G (target P Shift [Zero;w;wb])) : derives G (Eq yb xb).
Proof.
 assert (BC:derives G (Le (Succ (Succ (Add k d))) (input_bound P))) by (exact (input_field G P Scope [Succ (Succ (Add k d));b] 0 HS)).
 assert (BD:derives G (Le (Succ (Succ d)) (input_bound P))) by (eapply transitive;[do 2 apply successor_monotone;apply extend_left|exact BC]).
 pose proof (advance G P n k B d E F D Q HM HE HR HF HA HV BD HMapE HMapF) as ST.
 pose proof (ArithmeticRawInterchangeWitness.binder_replacement G P d n k B E D u w ub wb HM HE HR HMapE HU
 (forget_successor G (Succ (Add k d)) _ BC) HW HShiftU HShiftW) as RW.
 eapply (use_at G P b n k B (Succ d) (lifted D) (lifted Q) ub wb sb xb hb yb);[exact HP|exact HE| | | | | | | | |exact HI| | | |exact HO].
 - eapply transport;[|eapply and_left;exact RW];split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact HS];split;[apply successor,symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
 - eapply and_left;exact ST.
 - eapply and_left;eapply and_right;exact ST.
 - eapply and_left;do 2 eapply and_right;exact ST.
 - eapply and_left;do 3 eapply and_right;exact ST.
 - eapply and_left;do 4 eapply and_right;exact ST.
 - do 5 eapply and_right;exact ST.
 - eapply transport;[|exact HL];split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HJ];split;[apply successor,symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|eapply and_right;exact RW];split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticRawInterchangeBinder.

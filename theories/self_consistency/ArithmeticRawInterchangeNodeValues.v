(** Combine the two annotated child equalities. Products and lambdas use the proved binder obligation; application uses the same invariant at the same depth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant ArithmeticRawInterchangeBinder ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticScopeViews.
Module ArithmeticRawInterchangeNodeValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant.ArithmeticRawInterchangeInvariant.
Definition combine G q P n k B d E F u w a b sa sb ub xa xb D ha hb Q ya yb wb
 (HM:derives G (conditions P))
 (HPA:derives G (at_code P a)) (HPB:derives G (at_code P b))
 (HE:derives G (base_scoped P n k B)) (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);binary (tag q) a b]))
 (HR:derives G (represented P d B E)) (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F)) (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F)) (HV:derives G (selected P d F))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HIA:derives G (input P Substitute [d;u;a;sa]))
 (HIB:derives G (input P Substitute [next q d;ub;b;sb]))
 (HIL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (input_table P) (Succ (input_bound P)) u ub))
 (HEA:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;sa;xa]))
 (HEB:derives G (raw P ArithmeticRawReplacementProgram.Replace [next q (Add n d);ArithmeticRawReplacementNodeView.environment q E D;sb;xb]))
 (HEL:derives G (ArithmeticRawReplacementNodeView.link q (raw_table P) (Succ (bound P)) E D))
 (HFA:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;a;ha]))
 (HFB:derives G (raw P ArithmeticRawReplacementProgram.Replace [next q (Succ (Add n d));ArithmeticRawReplacementNodeView.environment q F Q;b;hb]))
 (HFL:derives G (ArithmeticRawReplacementNodeView.link q (raw_table P) (Succ (bound P)) F Q))
 (HOA:derives G (target P Substitute [d;w;ha;ya]))
 (HOB:derives G (target P Substitute [next q d;wb;hb;yb]))
 (HOL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (completion_table P) (Succ (completion_bound P)) w wb)) :
 derives G (Eq (binary (tag q) ya yb) (binary (tag q) xa xb)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (input_bound P) (input_table P) (Succ (Add k d)) a b (input_model G P HM) HS) as SC.
 apply binary_equal.
 - eapply (use_at G P a n k B d E F u w sa xa ha ya);
   [exact HPA|exact HE|exact HU|eapply and_left;exact SC|exact HR|exact HC|exact HF|exact HD|exact HA|exact HV|exact HIA|exact HEA|exact HFA|exact HW|exact HOA].
 - destruct q.
   + eapply ArithmeticRawInterchangeBinder.body;
     [exact HM|exact HPB|exact HE|exact HU|eapply and_right;exact SC|exact HR|exact HF|exact HA|exact HV|exact HIB|exact HEB|exact HFB|exact HW|exact HOB|exact HEL|exact HFL|exact HIL|exact HOL].
   + eapply ArithmeticRawInterchangeBinder.body;
     [exact HM|exact HPB|exact HE|exact HU|eapply and_right;exact SC|exact HR|exact HF|exact HA|exact HV|exact HIB|exact HEB|exact HFB|exact HW|exact HOB|exact HEL|exact HFL|exact HIL|exact HOL].
   + eapply (use_at G P b n k B d E F u w sb xb hb yb);
     [exact HPB|exact HE|exact HU|eapply and_right;exact SC|exact HR|exact HC|exact HF|exact HD|exact HA|exact HV| |exact HEB|exact HFB|exact HW|].
     * eapply transport;[|exact HIB];split;[apply eq_reflexivity|split;[apply symmetry;exact HIL|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
     * eapply transport;[|exact HOB];split;[apply eq_reflexivity|split;[apply symmetry;exact HOL|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticRawInterchangeNodeValues.

(** Construct the next binder environment with the existing iterated-environment theorem. Its actual shift and scope certificates discharge the recursive replacement call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalOperations ArithmeticRawReplacementTotalNodes ArithmeticRawReplacementTotalTransport ArithmeticIteratedEnvironmentNext ArithmeticIteratedEnvironmentSyntax.
Module ArithmeticRawReplacementTotalBinders.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse.ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalOperations.ArithmeticRawReplacementTotalOperations ArithmeticRawReplacementTotalNodes.ArithmeticRawReplacementTotalNodes ArithmeticRawReplacementTotalTransport.ArithmeticRawReplacementTotalTransport.
Definition kind (lam:bool):=if lam then LamNode else PiNode.
Definition lifted F:=binary GExtend F (unary TVar Zero).
Lemma kind_next lam n : next (kind lam) n=Succ n.
Proof. destruct lam;reflexivity. Qed.
Lemma kind_environment lam L F : body_environment (kind lam) L F=lifted F.
Proof. destruct lam;reflexivity. Qed.
Definition binder_value G lam P n k E d L a b F (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E))
 (HT:derives G (source P (Add k d) (binary (tag (kind lam)) a b)))
 (HL:derives G (lifted_scoped P (Add n d) (Add k d) L))
 (HA:derives G (certificate P (Add k d) (Add n d) L a))
 (HP:derives G (at_code P b)) (HB:derives G (source P (Succ (Add k d)) b))
 (HR:derives G (represented P (Succ d) E (lifted F)))
 (HS:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (environments P) L F))
 (HC:derives G (lifted_scoped P (Succ (Add n d)) (Succ (Add k d)) (lifted F))) :
 derives G (certificate P (Add k d) (Add n d) L (binary (tag (kind lam)) a b)).
Proof.
 eapply (node_total G (kind lam) P (Add k d) (Add n d) L F a b);
 [exact HM|exact HT|exact HL| |exact HA|].
 - destruct lam;exact (map_fact G P L F HM HS).
 - rewrite !kind_next,kind_environment.
   eapply (contexts_equal G P (Add k (Succ d)) (Add n (Succ d)) (lifted F) b);
   [apply arithmetic,addition_successor|apply arithmetic,addition_successor|].
   eapply (use_at G P b n k E (Succ d) (lifted F));[exact HP|exact HE| |exact HR|].
   + eapply ArithmeticFactTransport.transport;[|exact HB].
     split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]].
   + eapply ArithmeticFactTransport.transport;[|exact HC].
     split;[apply symmetry;apply arithmetic,addition_successor|split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition binder G lam P n k E d L a b (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E))
 (HT:derives G (source P (Add k d) (binary (tag (kind lam)) a b)))
 (HL:derives G (lifted_scoped P (Add n d) (Add k d) L))
 (HR:derives G (represented P d E L))
 (HA:derives G (certificate P (Add k d) (Add n d) L a))
 (HP:derives G (at_code P b)) (HB:derives G (source P (Succ (Add k d)) b)) :
 derives G (certificate P (Add k d) (Add n d) L (binary (tag (kind lam)) a b)).
Proof.
 assert (BD:derives G (Le (Succ d) (source_bound P))) by
 (eapply transitive;[apply successor_monotone,extend_left|exact (source_field G P (Succ (Add k d)) b 0 HB)]).
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite base_scoped_rename in PE;cbn [rename_term] in PE.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite source_rename,binary_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite lifted_scoped_rename in PL;cbn [rename_term] in PL.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite certificate_rename in PA;cbn [rename_term] in PA.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite at_rename in PP;cbn [rename_term] in PP.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite source_rename in PB;cbn [rename_term] in PB.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentNext.construct_next G (environments P) d n k E L (environment_conditions G P HM) BD HE HR)|].
 unfold shift_formula;rewrite certificate_rename,binary_rename;cbn [rename_term].
 eapply binder_value;[relax PM|relax PE|relax PT|relax PL|relax PA|relax PP|relax PB| | |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition node G q P n k E d L a b (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E))
 (HT:derives G (source P (Add k d) (binary (tag q) a b)))
 (HL:derives G (lifted_scoped P (Add n d) (Add k d) L)) (HR:derives G (represented P d E L))
 (HA:derives G (certificate P (Add k d) (Add n d) L a)) (HP:derives G (at_code P b))
 (HB:derives G (source P (next q (Add k d)) b)) :
 derives G (certificate P (Add k d) (Add n d) L (binary (tag q) a b)).
Proof.
 destruct q.
 - exact (binder G false P n k E d L a b HM HE HT HL HR HA HP HB).
 - exact (binder G true P n k E d L a b HM HE HT HL HR HA HP HB).
 - eapply (node_total G AppNode P (Add k d) (Add n d) L Zero a b);
   [exact HM|exact HT|exact HL|apply eq_reflexivity|exact HA|].
   exact (use_at G P b n k E d L HP HE HB HR HL).
Defined.

End ArithmeticRawReplacementTotalBinders.

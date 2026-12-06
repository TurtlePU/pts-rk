(** Weak steps return their actual count witness to the fixed raw count
    model. The auxiliary count carrier may cover the larger normalized model;
    its size never becomes a stored raw-data or code-reserve parameter. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram
 ArithmeticBoundedTermNodes ArithmeticTermNodesRecovery ArithmeticShiftNodesSyntax ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSubstitutionCodeSetup ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetCodeSyntax
 ArithmeticWeakTargetNodesSyntax ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve ArithmeticReadbackRawReserve.
Module ArithmeticRecoveredReadbackStep.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition recover_entry G N H B J t E L K
 (MN:derives G (ArithmeticTermNodesProgram.model N H))
 (MB:derives G (ArithmeticTermNodesProgram.model B J))
 (HE:derives G (ArithmeticBoundedTermNodes.entry N H K t))
 (HQ:derives G (Le (ArithmeticTermNodesProgram.query E L) B))
 (HT:derives G (Le t E)) (HK:derives G (Le K L)) : derives G (ArithmeticBoundedTermNodes.entry B J K t).
Proof.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S MB) as PB;rewrite ArithmeticTermNodesProgram.model_rename in PB.
 pose proof (renaming _ _ Datatypes.S HQ) as PQ;cbn [rename_formula] in PQ;rewrite ArithmeticTermNodesRecovery.query_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK.
 eapply ex_elim;[exact HE|];unfold shift_formula;rewrite ArithmeticBoundedTermNodes.entry_rename.
 eapply ArithmeticBoundedTermNodes.introduce;[eapply and_left;apply here|].
 eapply ArithmeticTermNodesRecovery.from_fields;
 [relax PN|relax PB|eapply and_right;apply here|relax PQ|relax PT|].
 eapply transitive;[eapply and_left;apply here|relax PK].
Defined.
Definition count_ceiling G a k A s
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (HS:derives G (Le s (Exp a))) : derives G (Le s (Exp A)).
Proof. eapply transitive;[exact HS|apply ArithmeticExponentLaws.monotone].
 exact (ArithmeticReadbackRawReserve.current G (Succ Zero) a k A HR). Defined.
Definition output_code G r C e h u
 (HU:derives G (ArithmeticReadbackStepReserve.result r C e h u)) : derives G (Le u (Exp C)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply enlarge;[|exact (and_right _ _ _ HU)].
 apply forget_successor;exact (ArithmeticReadbackRawReserve.current G r (Succ e) h C (and_left _ _ _ HU)).
Defined.
Definition weak_step G r W R V T N H B J K A C t n d u s a e k h
 (HM:derives G (ArithmeticWeakTargetCodeSetup.models W R V T N H K (Exp A) C))
 (MB:derives G (ArithmeticTermNodesProgram.model B J))
 (CW:derives G (ArithmeticWeakTargetNodesSyntax.capacity W V N (Exp A)))
 (CB:derives G (Le (ArithmeticTermNodesProgram.query (Exp C) (Exp A)) B))
 (HT:derives G (ArithmeticTermNodesProgram.fact B J t s))
 (ST:derives G (fact R (Succ W) Scope [n;t]))
 (HF:derives G (ArithmeticWeakTargetCodeSyntax.weak V T n t d u))
 (BN:derives G (Le (Add n s) K))
 (HS:derives G (Le s (Exp a)))
 (CR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (RC:derives G (Le (ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost K (Exp A)) (Exp A)) r))
 (HK:derives G (Le (Succ h) k))
 (ER:derives G (ArithmeticReadbackStepReserve.kept r C e k))
 (ET:derives G (envelope e t)) : derives G
 (And (ArithmeticReadbackCountReserve.result B J a h A u)
 (ArithmeticReadbackStepReserve.result r C (ArithmeticSubstitutionCodeSetup.budget K (Exp A) e s) h u)).
Proof.
 pose proof (ArithmeticWeakTargetCodeSetup.raw_models G W R V T N H K (Exp A) C HM) as RM.
 pose proof (ArithmeticSubstitutionCodeSetup.syntax_model G W R N H K (Exp A) C RM) as MR.
 pose proof (ArithmeticSubstitutionCodeSetup.node_model G W R N H K (Exp A) C RM) as MN.
 pose proof (ArithmeticWeakTargetCodeSetup.normalized_model G W R V T N H K (Exp A) C HM) as MT.
 pose proof (count_ceiling G a k A s CR HS) as BS.
 assert (TC:derives G (ArithmeticTermNodesProgram.fact N H t s)).
 { eapply ArithmeticTermNodesRecovery.from_fields;[exact MB|exact MN|exact HT|exact CW| |exact BS].
   eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Scope [n;t] 1 ST)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticReadbackStepReserve.weak_step G r W R V T N H K (Exp A) C t n d u s e k h HM TC ST HF BN BS RC HK ER ET) as EC.
 pose proof (ArithmeticReadbackCountReserve.weak_step G W R V T N H a k h A t n d u s MR MT MN CW TC HF HK CR HS) as NC.
 apply and_intro;[apply and_intro;[exact (and_left _ _ _ NC)|]|exact EC].
 eapply recover_entry;[exact MN|exact MB|exact (and_right _ _ _ NC)|exact CB|exact (output_code G r C _ h u EC)|].
 apply ArithmeticExponentLaws.monotone.
 exact (ArithmeticReadbackRawReserve.current G (Succ Zero) (ArithmeticReadbackCountReserve.next a) h A (and_left _ _ _ NC)).
Defined.
End ArithmeticRecoveredReadbackStep.
Print Assumptions ArithmeticRecoveredReadbackStep.recover_entry.
Print Assumptions ArithmeticRecoveredReadbackStep.weak_step.

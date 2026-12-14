(** Supported entries retain their actual small mass under fixed-model
    shift. Initial code-bounded readbacks receive opaque masses only once. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticUniformReadbackShift ArithmeticReadbackRecoveryBounds ArithmeticFactTransport
 ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackLookup
 ArithmeticEnvironmentReadbackLookupSyntax.
Module ArithmeticReadbackSupportEntry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.

Definition opaque G C H V T n t c v b
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (BB:derives G (Le b (mass_limit C))) (BC:derives G (Le (Succ c) b))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.ReadN [n;t;c;v])) :
 derives G (certificate C H V T n t v b).
Proof.
 eapply from_supported;[exact HM|exact BB|exact BC|].
 apply and_intro;[|exact HF].
 apply ArithmeticReadbackMassCarrier.opaque;[exact HM|eapply transitive;[exact BC|exact BB]].
Defined.

Definition shift_values G C H B R V T W U Z Q L n t v x y b c s
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (ArithmeticReadbackRecoveryBounds.destination L (code_limit C)) W))
 (CZ:derives G (Le (ArithmeticReadbackRecoveryBounds.normal L (code_limit C)) Z))
 (HA:derives G (fact R (Succ B) Shift [Zero;t;x]))
 (HB:derives G (fact R (Succ B) Shift [Zero;v;y]))
 (HN:derives G (Le (Succ n) L)) (BX:derives G (Le x L)) (BY:derives G (Le y L))
 (BB:derives G (Le b (mass_limit C)))
 (HF:derives G (value C H V T n t v b c s)) :
 derives G (certificate C H Z Q (Succ n) x y b).
Proof.
 pose proof (and_left _ _ _ HF) as BS.
 pose proof (and_right _ _ _ HF) as HD.
 pose proof (and_left _ _ _ HD) as MS.
 assert (BC:derives G (Le c (code_limit C))).
 { exact (fact_code G C H c s HM MS (transitive G _ _ _ BS BB)). }
 eapply from_supported;[exact HM|exact BB|exact BS|].
 apply and_intro;[exact MS|].
 exact (ArithmeticUniformReadbackShift.transport G B R V T L (code_limit C) W U Z Q true n Zero t c v x y
 MR MT MU MQ CW CZ (and_right _ _ _ HD) HA HB (zero G n) HN BX BC BY).
Defined.
Definition shift G C H B R V T W U Z Q L n t v x y b
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (ArithmeticReadbackRecoveryBounds.destination L (code_limit C)) W))
 (CZ:derives G (Le (ArithmeticReadbackRecoveryBounds.normal L (code_limit C)) Z))
 (HA:derives G (fact R (Succ B) Shift [Zero;t;x]))
 (HB:derives G (fact R (Succ B) Shift [Zero;v;y]))
 (HN:derives G (Le (Succ n) L))
 (BX:derives G (Le x L))
 (BY:derives G (Le y L))
 (BB:derives G (Le b (mass_limit C)))
 (HF:derives G (certificate C H V T n t v b)) :
 derives G (certificate C H Z Q (Succ n) x y b).
Proof.
 pose proof (push 2 (witness_limit C) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;cbn [rename_formula] in PHM;rewrite ArithmeticCertificateMassProgram.model_rename,carrier_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 2 (witness_limit C) G _ MR) as PMR;unfold ArithmeticQuantifierBlocks.raise in PMR;cbn [rename_formula] in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (push 2 (witness_limit C) G _ MT) as PMT;unfold ArithmeticQuantifierBlocks.raise in PMT;cbn [rename_formula] in PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (push 2 (witness_limit C) G _ MU) as PMU;unfold ArithmeticQuantifierBlocks.raise in PMU;cbn [rename_formula] in PMU;rewrite model_rename in PMU;cbn [map rename_term] in PMU.
 pose proof (push 2 (witness_limit C) G _ MQ) as PMQ;unfold ArithmeticQuantifierBlocks.raise in PMQ;cbn [rename_formula] in PMQ;rewrite ArithmeticNormalizedFacts.model_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (push 2 (witness_limit C) G _ CW) as PCW;unfold ArithmeticQuantifierBlocks.raise in PCW;cbn [rename_formula] in PCW;rewrite ArithmeticReadbackRecoveryBounds.destination_rename,code_limit_rename in PCW;cbn [map rename_term] in PCW.
 pose proof (push 2 (witness_limit C) G _ CZ) as PCZ;unfold ArithmeticQuantifierBlocks.raise in PCZ;cbn [rename_formula] in PCZ;rewrite ArithmeticReadbackRecoveryBounds.normal_rename,code_limit_rename in PCZ;cbn [map rename_term] in PCZ.
 pose proof (push 2 (witness_limit C) G _ HA) as PHA;unfold ArithmeticQuantifierBlocks.raise in PHA;cbn [rename_formula] in PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (push 2 (witness_limit C) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
 pose proof (push 2 (witness_limit C) G _ HN) as PHN;unfold ArithmeticQuantifierBlocks.raise in PHN;cbn [rename_formula] in PHN;cbn [map rename_term] in PHN.
 pose proof (push 2 (witness_limit C) G _ BX) as PBX;unfold ArithmeticQuantifierBlocks.raise in PBX;cbn [rename_formula] in PBX;cbn [map rename_term] in PBX.
 pose proof (push 2 (witness_limit C) G _ BY) as PBY;unfold ArithmeticQuantifierBlocks.raise in PBY;cbn [rename_formula] in PBY;cbn [map rename_term] in PBY.
 pose proof (push 2 (witness_limit C) G _ BB) as PBB;unfold ArithmeticQuantifierBlocks.raise in PBB;cbn [rename_formula] in PBB;cbn [map rename_term] in PBB.
 unfold certificate in HF;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF].
 unfold ArithmeticQuantifierBlocks.raise;rewrite certificate_rename.
 eapply shift_values;[relax PHM|relax PMR|relax PMT|relax PMU|relax PMQ|relax PCW|relax PCZ|relax PHA|relax PHB|relax PHN|relax PBX|relax PBY|relax PBB|apply here].
Defined.

Definition initial_value G C H V T M A W R Y J n E F b d i t v
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MA:derives G (ArithmeticHereditaryFacts.model M R (Succ W) A (Succ M)))
 (MJ:derives G (ArithmeticEnvironmentReadbackProgram.model Y T (Succ V) J (Succ Y)))
 (BB:derives G (Le b (mass_limit C))) (BD:derives G (Le (Succ d) b))
 (HE:derives G (ArithmeticEnvironmentReadbackProgram.fact J (Succ Y) n E F d))
 (HT:derives G (lookup M A E i t)) (HV:derives G (lookup M A F i v)) :
 derives G (certificate C H V T n t v b).
Proof.
 pose (P:=ArithmeticEnvironmentReadbackLookupSyntax.EnvironmentReadbackParameters Y T (Succ V) J M R (Succ W) A).
 assert (MP:derives G (ArithmeticEnvironmentReadbackLookupSyntax.conditions P)) by (apply and_intro;[exact MJ|exact MA]).
 pose proof (ArithmeticEnvironmentReadbackLookup.entry_readback G P E n F d i t v MP HE HT HV) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticCertificateMassProgram.model_rename,carrier_rename in PM.
 pose proof (renaming _ _ Datatypes.S BB) as PB.
 pose proof (renaming _ _ Datatypes.S BD) as PD.
 unfold ArithmeticEnvironmentReadbackLookupSyntax.certificate in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite certificate_rename.
 eapply opaque;[relax PM|relax PB| |].
 - eapply transitive;[apply successor_monotone;eapply and_left;apply here|relax PD].
 - eapply and_right;apply here.
Defined.
End ArithmeticReadbackSupportEntry.
Print Assumptions ArithmeticReadbackSupportEntry.shift.
Print Assumptions ArithmeticReadbackSupportEntry.initial_value.

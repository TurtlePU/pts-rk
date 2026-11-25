(** Construct the actual full shift and export it with the complete
    supported environment. No shift or root witness is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup
 ArithmeticTypedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerLift
 ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions ArithmeticBoundedWorkerOperations
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticTypingOffsetSetup ArithmeticTypedOffsetPrefix
 ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerRootFirst ArithmeticSupportedEnvironmentSyntax
 ArithmeticSupportedLiftEnvironmentFacts ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftReady ArithmeticSupportedLiftActions ArithmeticSupportedLiftResult
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticFiniteSetActions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedWorkerModelSyntax ArithmeticBoundedWorkerModels
 ArithmeticSupportedLiftConstruction ArithmeticSupportedPrefixCapacity ArithmeticTypingOffsetParameters.
Module ArithmeticSupportedLiftWorkerConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftActions.ArithmeticSupportedLiftActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Section Mode.
Variable retained:bool.
Definition covered_for G N L C (P Q:ArithmeticTypingOffsetParameters.parameters) h V D z S Lo r m Cb n Db d k E l F A T Z
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (EN:derives G (ArithmeticPairEnvelope.envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions (output N L C z)))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h V D))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state Q n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z))
 : derives G ((ArithmeticSupportedLiftResult.result_for retained) S P Q (output N L C z) (ArithmeticJointWorkerData.next_data N L C) r m Cb n Db d k E l F A T Z).
Proof.
 pose (B:=capacity (Succ (ArithmeticBoundedWorkerLimits.model_limit N L))).
 pose proof (push 17 B G _ MP) as PMP;unfold raise in PMP;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMP.
 pose proof (push 17 B G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMQ.
 pose proof (push 17 B G _ MK) as PMK;unfold raise in PMK;rewrite ArithmeticHereditaryNormalSetup.conditions_rename,output_rename in PMK.
 pose proof (push 17 B G _ CP) as PCP;unfold raise in PCP;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCP.
 pose proof (push 17 B G _ CQ) as PCQ;unfold raise in PCQ;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCQ.
 pose proof (push 17 B G _ CV) as PCV;unfold raise in PCV;cbn [rename_formula] in PCV.
 rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_rename in PCV.
 pose proof (push 17 B G _ DH) as PDH;unfold raise in PDH;cbn [rename_formula] in PDH.
 pose proof (push 17 B G _ UD) as PUD;unfold raise in PUD;cbn [rename_formula] in PUD.
 rewrite ArithmeticJointWorkerDataGuards.next_data_rename in PUD.
 pose proof (push 17 B G _ FD) as PFD;unfold raise in PFD;cbn [rename_formula] in PFD.
 pose proof (push 17 B G _ PF) as PPF;unfold raise in PPF;rewrite ArithmeticTypedOffsetPrefix.state_rename in PPF.
 pose proof (push 17 B G _ HW) as PHW;unfold raise in PHW;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PHW.
 pose proof (push 17 B G _ MS) as PMS;unfold raise in PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS.
 pose proof (push 17 B G _ HE) as PHE;unfold raise in PHE;rewrite (ArithmeticSupportedEnvironmentSyntax.environment_rename_for retained) in PHE.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 17 B);[|exact (ArithmeticBoundedWorkerModels.construct G N L MN EN)].
 unfold raise;rewrite (ArithmeticSupportedLiftResult.result_rename_for retained),output_rename,ArithmeticJointWorkerDataGuards.next_data_rename.
 eapply ((ArithmeticSupportedLiftConstruction.covered_for retained) _ (ArithmeticHereditaryNormalSetup.up_parameters 17 N) (up 17 L) (up 17 C) (ArithmeticTypingOffsetParameters.up_parameters 17 P) (ArithmeticTypingOffsetParameters.up_parameters 17 Q) (up 17 h) (up 17 V) (up 17 D) (fun j=>Var (16-j)) (fun j=>up 17 (z j)) (ArithmeticHereditaryNormalSetup.up_parameters 17 S) (up 17 Lo) (up 17 r) (up 17 m) (up 17 Cb) (up 17 n) (up 17 Db) (up 17 d) (up 17 k) (up 17 E) (up 17 l) (up 17 F) (up 17 A) (up 17 T) (up 17 Z)).
 - apply here.
 - apply under;exact PMP.
 - apply under;exact PMQ.
 - apply under;exact PMK.
 - apply under;exact PCP.
 - apply under;exact PCQ.
 - apply under;exact PCV.
 - apply under;exact PDH.
 - apply under;exact PUD.
 - apply under;exact PFD.
 - apply under;exact PPF.
 - apply under;exact PHW.
 - apply under;exact PMS.
 - apply under;exact PHE.
Defined.

Definition construct_for G N L C Cs Rs Ns Ct Rt Nt h V D p q z S Lo r m Cb n Db d k E l F A T Z
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (EN:derives G (ArithmeticPairEnvelope.envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (selected Cs Rs Ns h V D p)))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected Ct Rt Nt h V D q)))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions (output N L C z)))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected Ct Rt Nt h V D q) n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) N Lo r m Cb n Db d k E l F Z))
 : derives G ((ArithmeticSupportedLiftResult.result_for retained) S (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) (output N L C z) (ArithmeticJointWorkerData.next_data N L C) r m Cb n Db d k E l F A T Z).
Proof. exact (covered_for G N L C (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q)
 h V D z S Lo r m Cb n Db d k E l F A T Z MN EN MP MQ MK
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q)
 CV DH UD FD PF HW MS HE). Defined.
End Mode.
Definition construct := construct_for false.
End ArithmeticSupportedLiftWorkerConstruction.
Print Assumptions ArithmeticSupportedLiftWorkerConstruction.construct.

Print Assumptions ArithmeticSupportedLiftWorkerConstruction.covered_for.

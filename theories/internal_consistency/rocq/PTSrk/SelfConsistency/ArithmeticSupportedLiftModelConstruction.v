(** Construct the actual full shift and export it with the complete
    supported environment. No shift or root witness is an input. *)
From Stdlib Require Import Lists.List Lia.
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
 ArithmeticSupportedLiftConstruction ArithmeticSupportedLiftWorkerConstruction
 ArithmeticSupportedLiftModelResult ArithmeticPositiveModelTelescope ArithmeticJointWorkerHelperModels ArithmeticSupportedPrefixCapacity ArithmeticTypingOffsetParameters.
Module ArithmeticSupportedLiftModelConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftActions.ArithmeticSupportedLiftActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Section Mode.
Variable retained:bool.
Definition covered_for G N L C (P Q:ArithmeticTypingOffsetParameters.parameters) h V D S Lo r m Cb n Db d k E l F A T Z
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (EN:derives G (ArithmeticPairEnvelope.envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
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
 : derives G ((ArithmeticSupportedLiftModelResult.package_for retained) S P Q N L C r m Cb n Db d k E l F A T Z).
Proof.
 pose (qs:=ArithmeticJointWorkerHelperModels.requests N L (ArithmeticJointWorkerData.next_data N L C)).
 assert (LEN:length qs=4) by reflexivity.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ MN) as PMN;rewrite LEN in PMN;unfold raise in PMN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMN.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ EN) as PEN;rewrite LEN in PEN;unfold raise in PEN;rewrite ArithmeticCallEnvelope.envelope_rename in PEN.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ MP) as PMP;rewrite LEN in PMP;unfold raise in PMP;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMP.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ MQ) as PMQ;rewrite LEN in PMQ;unfold raise in PMQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMQ.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ CP) as PCP;rewrite LEN in PCP;unfold raise in PCP;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCP.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ CQ) as PCQ;rewrite LEN in PCQ;unfold raise in PCQ;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCQ.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ CV) as PCV;rewrite LEN in PCV;unfold raise in PCV;cbn [rename_formula] in PCV.
 rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_rename in PCV.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ DH) as PDH;rewrite LEN in PDH;unfold raise in PDH;cbn [rename_formula] in PDH.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ UD) as PUD;rewrite LEN in PUD;unfold raise in PUD;cbn [rename_formula] in PUD.
 rewrite ArithmeticJointWorkerDataGuards.next_data_rename in PUD.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ FD) as PFD;rewrite LEN in PFD;unfold raise in PFD;cbn [rename_formula] in PFD.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ PF) as PPF;rewrite LEN in PPF;unfold raise in PPF;rewrite ArithmeticTypedOffsetPrefix.state_rename in PPF.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ HW) as PHW;rewrite LEN in PHW;unfold raise in PHW;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PHW.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ MS) as PMS;rewrite LEN in PMS;unfold raise in PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS.
 pose proof (ArithmeticPositiveModelTelescope.push qs G _ HE) as PHE;rewrite LEN in PHE;unfold raise in PHE;rewrite (ArithmeticSupportedEnvironmentSyntax.environment_rename_for retained) in PHE.
 eapply (ArithmeticJointWorkerHelperModels.with_models G N L (ArithmeticJointWorkerData.next_data N L C)).
 unfold raise;rewrite (ArithmeticSupportedLiftModelResult.package_rename_for retained).
 match goal with |-derives ?GC _=>assert (MK:derives GC (ArithmeticHereditaryNormalSetup.conditions (output (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (fun j=>Var (3-j))))) end.
 { unfold output,ArithmeticHereditaryNormalSetup.up_parameters,up;rewrite <-(ArithmeticJointWorkerDataGuards.next_data_rename N L C (fun j=>4+j));apply here. }
 eapply (ArithmeticSupportedLiftModelResult.introduce_for retained) with (Rk:=Var 3) (Nk:=Var 2) (Tk:=Var 1) (Ek:=Var 0).
 - unfold ArithmeticSupportedLiftModelResult.storage,ArithmeticHereditaryNormalSetup.up_parameters,up;rewrite <-(ArithmeticJointWorkerDataGuards.next_data_rename N L C (fun j=>4+j)).
   apply under;exact (ArithmeticJointWorkerHelperModels.table_bound (ArithmeticPositiveModelTelescope.context qs G) N L (ArithmeticJointWorkerData.next_data N L C) 0 ltac:(lia) (ArithmeticPositiveModelTelescope.certify qs G)).
 - unfold ArithmeticSupportedLiftModelResult.storage,ArithmeticHereditaryNormalSetup.up_parameters,up;rewrite <-(ArithmeticJointWorkerDataGuards.next_data_rename N L C (fun j=>4+j)).
   apply under;exact (ArithmeticJointWorkerHelperModels.table_bound (ArithmeticPositiveModelTelescope.context qs G) N L (ArithmeticJointWorkerData.next_data N L C) 1 ltac:(lia) (ArithmeticPositiveModelTelescope.certify qs G)).
 - unfold ArithmeticSupportedLiftModelResult.storage,ArithmeticHereditaryNormalSetup.up_parameters,up;rewrite <-(ArithmeticJointWorkerDataGuards.next_data_rename N L C (fun j=>4+j)).
   apply under;exact (ArithmeticJointWorkerHelperModels.table_bound (ArithmeticPositiveModelTelescope.context qs G) N L (ArithmeticJointWorkerData.next_data N L C) 2 ltac:(lia) (ArithmeticPositiveModelTelescope.certify qs G)).
 - unfold ArithmeticSupportedLiftModelResult.storage,ArithmeticHereditaryNormalSetup.up_parameters,up;rewrite <-(ArithmeticJointWorkerDataGuards.next_data_rename N L C (fun j=>4+j)).
   apply under;exact (ArithmeticJointWorkerHelperModels.table_bound (ArithmeticPositiveModelTelescope.context qs G) N L (ArithmeticJointWorkerData.next_data N L C) 3 ltac:(lia) (ArithmeticPositiveModelTelescope.certify qs G)).
 - apply and_intro;[exact MK|].
   eapply ((ArithmeticSupportedLiftWorkerConstruction.covered_for retained) _ (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (up 4 h) (up 4 V) (up 4 D) (fun j=>Var (3-j)) (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (up 4 Lo) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z)).
   + apply under;exact PMN.
   + apply under;exact PEN.
   + apply under;exact PMP.
   + apply under;exact PMQ.
   + exact MK.
   + apply under;exact PCP.
   + apply under;exact PCQ.
   + apply under;exact PCV.
   + apply under;exact PDH.
   + apply under;exact PUD.
   + apply under;exact PFD.
   + apply under;exact PPF.
   + apply under;exact PHW.
   + apply under;exact PMS.
   + apply under;exact PHE.
Defined.

Definition construct_for G N L C Cs Rs Ns Ct Rt Nt h V D p q S Lo r m Cb n Db d k E l F A T Z
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (EN:derives G (ArithmeticPairEnvelope.envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (selected Cs Rs Ns h V D p)))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected Ct Rt Nt h V D q)))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected Ct Rt Nt h V D q) n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) N Lo r m Cb n Db d k E l F Z))
 : derives G ((ArithmeticSupportedLiftModelResult.package_for retained) S (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) N L C r m Cb n Db d k E l F A T Z).
Proof. exact (covered_for G N L C (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q)
 h V D S Lo r m Cb n Db d k E l F A T Z MN EN MP MQ
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q)
 CV DH UD FD PF HW MS HE). Defined.
End Mode.
Definition construct := construct_for false.
End ArithmeticSupportedLiftModelConstruction.
Print Assumptions ArithmeticSupportedLiftModelConstruction.construct.

Print Assumptions ArithmeticSupportedLiftModelConstruction.covered_for.

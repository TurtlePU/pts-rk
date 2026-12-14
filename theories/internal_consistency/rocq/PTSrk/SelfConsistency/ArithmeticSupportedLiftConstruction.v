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
 ArithmeticSupportedLiftReady ArithmeticSupportedLiftActions ArithmeticSupportedLiftResult ArithmeticSupportedPrefixCapacity ArithmeticTypingOffsetParameters.
Module ArithmeticSupportedLiftConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftActions.ArithmeticSupportedLiftActions.
Lemma first_certificate P n E :
 ArithmeticWorkerRootFirst.certificate (ArithmeticBoundedWorkerSetup.lifts P)
 (ArithmeticBoundedWorkerSyntax.worker_bound P) (ArithmeticBoundedWorkerSetup.root_exponent P)
 (ArithmeticBoundedWorkerSyntax.range_bound P)
 (ArithmeticHereditaryNaturalitySetup.worker_table (ArithmeticBoundedWorkerSetup.transport P)) n E =
 BEx (ArithmeticBoundedWorkerSyntax.range_bound P)
 (And (ArithmeticBoundedWorkerLift.envshift (ArithmeticBoundedWorkerSetup.rename_parameters Datatypes.S P) (shift_term E) (Var 0))
 (ArithmeticBoundedWorkerSyntax.rooted (ArithmeticBoundedWorkerSetup.rename_parameters Datatypes.S P)
 (shift_term n) (shift_term E) (ArithmeticLiftedEnvironmentSyntax.lifted (Var 0)))).
Proof.
 unfold ArithmeticWorkerRootFirst.certificate,ArithmeticWorkerRootFirst.point,
 ArithmeticBoundedWorkerLift.envshift,ArithmeticBoundedWorkerSyntax.rooted.
 rewrite <-ArithmeticBoundedWorkerSetup.root_exponent_rename;reflexivity.
Qed.
Section Mode.
Variable retained:bool.
Definition covered_root_for G N L C (P Q:ArithmeticTypingOffsetParameters.parameters) h V D w z S Lo r m Cb n Db d k E l F A T Z Y
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions (worker N L w)))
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
 (HX:derives G (ArithmeticBoundedWorkerLift.envshift (worker N L w) Z Y))
 (HR:derives G (ArithmeticBoundedWorkerSyntax.rooted (worker N L w) l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 : derives G ((ArithmeticSupportedLiftResult.result_for retained) S P Q (output N L C z) (ArithmeticJointWorkerData.next_data N L C) r m Cb n Db d k E l F A T Z).
Proof.
 pose proof (ArithmeticSupportedLiftReady.covered N L C P Q h V D w z G d l F r A T Z Y n Db
 MW MP MQ MK CP CQ CV DH UD FD PF HW HX HR (and_left _ _ _ (and_right _ _ _ HE))) as HF.
 pose proof (ArithmeticSupportedLiftEnvironmentFacts.transport_fact G (worker N L w) P Q (output N L C z) (ArithmeticJointWorkerData.next_data N L C) d l F T Z Y
 ArithmeticHereditaryProgram.EnvShift [Z;Y] HF HX) as HY.
 eapply (ArithmeticSupportedLiftResult.introduce_for retained) with (Y:=Y).
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Z;Y] 1 HY).
 - apply and_intro;[exact HY|].
   exact ((ArithmeticSupportedLiftReady.covered_environment retained) N L C P Q h V D w z G d l F r A T Z Y n Db
    MW MP MQ MK CP CQ CV DH UD FD PF HW HX HR S Lo m Cb k E MS HE).
Defined.
Definition covered_for G N L C (P Q:ArithmeticTypingOffsetParameters.parameters) h V D w z S Lo r m Cb n Db d k E l F A T Z
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions (worker N L w)))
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
 assert (SC:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (ArithmeticBoundedWorkerSetup.transport (worker N L w)))
  (Succ (ArithmeticBoundedWorkerSyntax.range_bound (worker N L w))) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [l;k;Z])).
 { exact (ArithmeticBoundedWorkerOperations.export_source G (worker N L w) ArithmeticHereditaryProgram.EnvScope [l;k;Z] MW (and_left _ _ _ HE)). }
 pose proof (ArithmeticBoundedWorkerLift.first_root G (worker N L w) r l Z A T k MW HW SC) as ROOT.
 rewrite first_certificate,worker_rename in ROOT.
 pose proof (renaming _ _ Datatypes.S MW) as PMW;rewrite ArithmeticBoundedWorkerSetup.conditions_rename,worker_rename in PMW.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMP.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite ArithmeticHereditaryNormalSetup.conditions_rename,output_rename in PMK.
 pose proof (renaming _ _ Datatypes.S CP) as PCP;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCP.
 pose proof (renaming _ _ Datatypes.S CQ) as PCQ;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren in PCQ.
 pose proof (renaming _ _ Datatypes.S CV) as PCV;cbn [rename_formula] in PCV;rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_rename in PCV.
 pose proof (renaming _ _ Datatypes.S DH) as PDH;cbn [rename_formula rename_term] in PDH.
 pose proof (renaming _ _ Datatypes.S UD) as PUD;cbn [rename_formula] in PUD;rewrite ArithmeticJointWorkerDataGuards.next_data_rename in PUD.
 pose proof (renaming _ _ Datatypes.S FD) as PFD;cbn [rename_formula rename_term] in PFD.
 pose proof (renaming _ _ Datatypes.S PF) as PPF;rewrite ArithmeticTypedOffsetPrefix.state_rename in PPF.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PHW.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticCheckerFacts.model_rename in PMS.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite (ArithmeticSupportedEnvironmentSyntax.environment_rename_for retained) in PHE.
 eapply ex_elim;[exact ROOT|].
 unfold shift_formula;rewrite (ArithmeticSupportedLiftResult.result_rename_for retained),output_rename,
 ArithmeticJointWorkerDataGuards.next_data_rename.
 eapply (covered_root_for _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S N) (shift_term L) (shift_term C) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q) (shift_term h) (shift_term V) (shift_term D) (fun j=>shift_term (w j)) (fun j=>shift_term (z j)) (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S S) (shift_term Lo) (shift_term r) (shift_term m) (shift_term Cb) (shift_term n) (shift_term Db) (shift_term d) (shift_term k) (shift_term E) (shift_term l) (shift_term F) (shift_term A) (shift_term T) (shift_term Z) (Var 0)).
 - apply under;exact PMW.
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
 - eapply and_left;eapply and_right;apply here.
 - do 2 eapply and_right;apply here.
Defined.

Definition from_root_for G N L C Cs Rs Ns Ct Rt Nt h V D w p q z S Lo r m Cb n Db d k E l F A T Z Y
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions (worker N L w)))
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
 (HX:derives G (ArithmeticBoundedWorkerLift.envshift (worker N L w) Z Y))
 (HR:derives G (ArithmeticBoundedWorkerSyntax.rooted (worker N L w) l Z (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 : derives G ((ArithmeticSupportedLiftResult.result_for retained) S (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) (output N L C z) (ArithmeticJointWorkerData.next_data N L C) r m Cb n Db d k E l F A T Z).
Proof. exact (covered_root_for G N L C (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) h V D w z S Lo r m Cb n Db d k E l F A T Z Y MW MP MQ MK
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q) CV DH UD FD PF HW MS HE HX HR). Defined.
Definition construct_for G N L C Cs Rs Ns Ct Rt Nt h V D w p q z S Lo r m Cb n Db d k E l F A T Z
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions (worker N L w)))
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
Proof. exact (covered_for G N L C (selected Cs Rs Ns h V D p) (selected Ct Rt Nt h V D q) h V D w z S Lo r m Cb n Db d k E l F A T Z MW MP MQ MK
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q) CV DH UD FD PF HW MS HE). Defined.
End Mode.
Definition from_root := from_root_for false.
Definition construct := construct_for false.
End ArithmeticSupportedLiftConstruction.
Print Assumptions ArithmeticSupportedLiftConstruction.from_root.
Print Assumptions ArithmeticSupportedLiftConstruction.construct.

Print Assumptions ArithmeticSupportedLiftConstruction.covered_for.

(** Preserve the source memory for the actual returned shift, independently
    of the temporary tables used to construct it. Uniqueness identifies the
    reconstructed shift with the already accepted output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNaturalitySetup ArithmeticTypedEnvironmentSyntax ArithmeticEnvironmentShiftFunctionality
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypedOffsetPrefix ArithmeticLiftedEnvironmentSyntax
 ArithmeticRetainedLambdaMemory ArithmeticRetainedLambdaMemoryLift ArithmeticSupportedLiftFrame
 ArithmeticSupportedLiftEnvironmentFacts ArithmeticSupportedLiftReady ArithmeticSupportedLiftResult
 ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances ArithmeticSupportedLiftConstruction ArithmeticSupportedLiftActions
 ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerLift ArithmeticBoundedWorkerOperations
 ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards
 ArithmeticFiniteSetActions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedWorkerModels.
Module ArithmeticRetainedLambdaMemoryReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances.ArithmeticSupportedLiftInstances
 ArithmeticSupportedLiftActions.ArithmeticSupportedLiftActions.
Local Abbreviation mem:=ArithmeticRetainedLambdaMemory.entries.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Lemma entries_sub S O P N L m D d k C Z f:subst_formula f (mem S O P N L m D d k C Z)=
 mem (subst_parameters f S) (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (subst_parameters f N) (subst_term f L) (subst_term f m) (subst_term f D) (subst_term f d)
 (subst_term f k) (subst_term f C) (subst_term f Z).
Proof.
 unfold ArithmeticRetainedLambdaMemory.entries;rewrite ArithmeticUniversalBlocks.block_subst,
 ArithmeticRetainedLambdaMemory.at_index_sub,!up_parameters_subst,
 ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Definition environment_equal G S O P N L m D d k C Z Y (eq:derives G (Eq Z Y))
 (H:derives G (mem S O P N L m D d k C Z)):derives G (mem S O P N L m D d k C Y).
Proof.
 pose proof (eq_subst G Z Y (mem (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S O)
  (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
  (shift_term L) (shift_term m) (shift_term D) (shift_term d) (shift_term k) (shift_term C) (Var 0))) as move.
 unfold inst in move;rewrite !entries_sub,!parameters_inst,
  !ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in move;exact (move eq H).
Defined.
Definition from_root G S O W P Q K Lo L m D d k E l F A T Z X Y
 (HF:derives G (ArithmeticSupportedLiftFrame.frame W P Q K L d l F T Z X))
 (MS:derives G (ArithmeticCheckerFacts.model (syntax_bound S) (syntax_table S) (Succ (syntax_bound S))))
 (HE:derives G (mem S O Q (ArithmeticBoundedWorkerSetup.source W) Lo m D d k E Z))
 (HY:derives G (ArithmeticSupportedLiftResult.shifted K Z Y)):
 derives G (mem S O Q K L m D (Succ d) (Succ k) (ArithmeticCheckerProgram.binary GExtend E A) (lift Y)).
Proof.
 pose proof (ArithmeticSupportedLiftFrame.output_models _ _ _ _ _ _ _ _ _ _ _ _ HF) as mk.
 assert (same:derives G (Eq X Y)).
 { eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;
   [exact (original_model _ _ mk)|exact (worker_model _ _ mk)| |exact HY].
   eapply ArithmeticSupportedLiftEnvironmentFacts.transport_fact;
   [exact HF|exact (ArithmeticSupportedLiftFrame.environment_shift _ _ _ _ _ _ _ _ _ _ _ _ HF)]. }
 eapply environment_equal;[unfold lift,ArithmeticLiftedEnvironmentSyntax.lifted;
   apply ArithmeticBinaryConstructors.binary_equal;[exact same|apply eq_reflexivity]|].
 eapply ArithmeticRetainedLambdaMemoryLift.construct;[exact HF|exact MS|exact HE].
Defined.
Definition construct G S O N L C Cs Rs Ns Ct Rt Nt h V D w p q z Lo m Db d k E l F A T Z Y r n
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions (worker N L w)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (selected Cs Rs Ns h V D p)))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected Ct Rt Nt h V D q)))
 (MK:derives G (conditions (output N L C z)))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h)) (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected Ct Rt Nt h V D q) n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (syntax_bound S) (syntax_table S) (Succ (syntax_bound S))))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped N l k Z))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z))
 (HE:derives G (mem S O (selected Ct Rt Nt h V D q) N Lo m Db d k E Z))
 (HY:derives G (ArithmeticSupportedLiftResult.shifted (output N L C z) Z Y)):
 derives G (mem S O (selected Ct Rt Nt h V D q) (output N L C z)
  (ArithmeticJointWorkerData.next_data N L C) m Db (Succ d) (Succ k) (ArithmeticCheckerProgram.binary GExtend E A) (lift Y)).
Proof.
 pose proof (ArithmeticBoundedWorkerOperations.export_source G (worker N L w)
  ArithmeticHereditaryProgram.EnvScope [l;k;Z] MW SC) as scope0.
 pose proof (ArithmeticBoundedWorkerLift.first_root G (worker N L w) r l Z A T k MW HW scope0) as root.
 rewrite ArithmeticSupportedLiftConstruction.first_certificate,worker_rename in root.
 pose proof (renaming _ _ Datatypes.S MW) as mw;rewrite ArithmeticBoundedWorkerSetup.conditions_rename,worker_rename in mw.
 pose proof (renaming _ _ Datatypes.S MP) as mp;rewrite ArithmeticTypingOffsetSetup.conditions_rename,selected_rename in mp.
 pose proof (renaming _ _ Datatypes.S MQ) as mq;rewrite ArithmeticTypingOffsetSetup.conditions_rename,selected_rename in mq.
 pose proof (renaming _ _ Datatypes.S MK) as mk;rewrite conditions_rename,output_rename in mk.
 pose proof (renaming _ _ Datatypes.S CV) as cv;cbn [rename_formula] in cv;rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_rename in cv.
 pose proof (renaming _ _ Datatypes.S DH) as dh.
 pose proof (renaming _ _ Datatypes.S UD) as ud;cbn [rename_formula] in ud;rewrite ArithmeticJointWorkerDataGuards.next_data_rename in ud.
 pose proof (renaming _ _ Datatypes.S FD) as fd.
 pose proof (renaming _ _ Datatypes.S PF) as pf;rewrite ArithmeticTypedOffsetPrefix.state_rename,selected_rename in pf.
 pose proof (renaming _ _ Datatypes.S HW) as hw;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in hw.
 pose proof (renaming _ _ Datatypes.S MS) as ms;rewrite ArithmeticCheckerFacts.model_rename in ms.
 pose proof (renaming _ _ Datatypes.S NF) as nf;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in nf.
 pose proof (renaming _ _ Datatypes.S HE) as he;rewrite ArithmeticRetainedLambdaMemory.entries_ren,selected_rename in he.
 pose proof (renaming _ _ Datatypes.S HY) as hy;rewrite ArithmeticSupportedLiftResult.shifted_rename,output_rename in hy.
 eapply ex_elim;[exact root|].
 unfold shift_formula;rewrite ArithmeticRetainedLambdaMemory.entries_ren,selected_rename,output_rename,
  ArithmeticJointWorkerDataGuards.next_data_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename.
 eapply (from_root _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S O)
  (worker (rename_parameters Datatypes.S N) (shift_term L) (fun j=>shift_term (w j)))
  (selected (shift_term Cs) (shift_term Rs) (shift_term Ns) (shift_term h) (shift_term V) (shift_term D) (fun j=>shift_term (p j)))
  _ _ (shift_term Lo) _ _ _ _ _ _ _ _ _ _ _ (Var 0)).
 - eapply ArithmeticSupportedLiftReady.ready;
   [relax mw|relax mp|relax mq|relax mk|relax cv|relax dh|relax ud|relax fd|relax pf|relax hw|
    eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|relax nf].
 - relax ms.
 - relax he.
 - relax hy.
Defined.
Definition allocated G S O N L C Cs Rs Ns Ct Rt Nt h V D p q z Lo m Db d k E l F A T Z Y r n
 (MN:derives G (conditions N))
 (EN:derives G (ArithmeticPairEnvelope.envelope L (worker_bound N)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (selected Cs Rs Ns h V D p)))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected Ct Rt Nt h V D q)))
 (MK:derives G (conditions (output N L C z)))
 (CV:derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit N L) V))
 (DH:derives G (Le (Succ d) h)) (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (FD:derives G (Le F D))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected Ct Rt Nt h V D q) n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (syntax_bound S) (syntax_table S) (Succ (syntax_bound S))))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped N l k Z))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z))
 (HE:derives G (mem S O (selected Ct Rt Nt h V D q) N Lo m Db d k E Z))
 (HY:derives G (ArithmeticSupportedLiftResult.shifted (output N L C z) Z Y)):
 derives G (mem S O (selected Ct Rt Nt h V D q) (output N L C z)
  (ArithmeticJointWorkerData.next_data N L C) m Db (Succ d) (Succ k) (ArithmeticCheckerProgram.binary GExtend E A) (lift Y)).
Proof.
 pose (B:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticBoundedWorkerLimits.model_limit N L))).
 pose proof (push 17 B G _ MP) as mp;unfold raise in mp;rewrite ArithmeticTypingOffsetSetup.conditions_rename,selected_rename in mp.
 pose proof (push 17 B G _ MQ) as mq;unfold raise in mq;rewrite ArithmeticTypingOffsetSetup.conditions_rename,selected_rename in mq.
 pose proof (push 17 B G _ MK) as mk;unfold raise in mk;rewrite conditions_rename,output_rename in mk.
 pose proof (push 17 B G _ CV) as cv;unfold raise in cv;cbn [rename_formula] in cv;rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_rename in cv.
 pose proof (push 17 B G _ DH) as dh.
 pose proof (push 17 B G _ UD) as ud;unfold raise in ud;cbn [rename_formula] in ud;rewrite ArithmeticJointWorkerDataGuards.next_data_rename in ud.
 pose proof (push 17 B G _ FD) as fd.
 pose proof (push 17 B G _ PF) as pf;unfold raise in pf;rewrite ArithmeticTypedOffsetPrefix.state_rename,selected_rename in pf.
 pose proof (push 17 B G _ HW) as hw;unfold raise in hw;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in hw.
 pose proof (push 17 B G _ MS) as ms;unfold raise in ms;rewrite ArithmeticCheckerFacts.model_rename in ms.
 pose proof (push 17 B G _ SC) as sc;unfold raise in sc;rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename in sc.
 pose proof (push 17 B G _ NF) as nf;unfold raise in nf;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in nf.
 pose proof (push 17 B G _ HE) as he;unfold raise in he;rewrite ArithmeticRetainedLambdaMemory.entries_ren,selected_rename in he.
 pose proof (push 17 B G _ HY) as hy;unfold raise in hy;rewrite ArithmeticSupportedLiftResult.shifted_rename,output_rename in hy.
 eapply (eliminate 17 B);[|exact (ArithmeticBoundedWorkerModels.construct G N L MN EN)].
 unfold raise;rewrite ArithmeticRetainedLambdaMemory.entries_ren,selected_rename,output_rename,
  ArithmeticJointWorkerDataGuards.next_data_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename.
 eapply (construct _ (up_parameters 17 S) (up_parameters 17 O) (up_parameters 17 N)
  (up 17 L) (up 17 C) (up 17 Cs) (up 17 Rs) (up 17 Ns) (up 17 Ct) (up 17 Rt) (up 17 Nt)
  (up 17 h) (up 17 V) (up 17 D) (fun j=>Var (16-j))
  (fun j=>up 17 (p j)) (fun j=>up 17 (q j)) (fun j=>up 17 (z j))
  (up 17 Lo) (up 17 m) (up 17 Db) (up 17 d) (up 17 k) (up 17 E) (up 17 l) (up 17 F)
  (up 17 A) (up 17 T) (up 17 Z) (up 17 Y) (up 17 r) (up 17 n));
 [apply here|relax mp|relax mq|relax mk|relax cv|relax dh|relax ud|relax fd|relax pf|relax hw|
  relax ms|relax sc|relax nf|relax he|relax hy].
Defined.
End ArithmeticRetainedLambdaMemoryReturn.
Print Assumptions ArithmeticRetainedLambdaMemoryReturn.from_root.
Print Assumptions ArithmeticRetainedLambdaMemoryReturn.construct.
Print Assumptions ArithmeticRetainedLambdaMemoryReturn.allocated.

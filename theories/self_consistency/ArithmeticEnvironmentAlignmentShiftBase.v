(** The insertion-at-zero branch under both actual environment shifts.
    Its pointwise tail is transported by the already proved map induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticEnvironmentShiftView ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations
 ArithmeticEnvironmentMapShift ArithmeticEnvironmentAlignmentSetup.
Module ArithmeticEnvironmentAlignmentShiftBase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup
 ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup.
Definition base_value G P k E F v X Z (HM:derives G (conditions P)) (HK:derives G (Le (Succ k) (worker_bound P)))
 (HP:derives G (mapped P k E F)) (HX:derives G (envshift P E X)) (HZ:derives G (envshift P (binary GExtend F v) Z)) :
 derives G (aligned P Zero (Succ k) X Z).
Proof.
 pose proof (env_field G P E X 1 HX) as BX.
 pose proof (env_field G P (binary GExtend F v) Z 1 HZ) as BZ.
 pose proof (push 2 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (worker_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 pose proof (push 2 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite mapped_rename in PP.
 pose proof (push 2 (worker_bound P) G _ HX) as PX;unfold raise in PX;rewrite envshift_rename in PX.
 pose proof (push 2 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX.
 pose proof (push 2 (worker_bound P) G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula] in PBZ.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) F v Z
  (worker_model G P (core G P HM)) HZ) as HV.
 unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite aligned_rename;cbn [rename_term].
 eapply transport;[|eapply (base _ (up_parameters 2 P) (Succ (up 2 k)) (up 2 X) (Var 1) (Var 0));
  [apply under;exact PM|apply under;exact PK|apply under;exact PBX| |]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;eapply and_left;apply here|exact tt]]]].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBZ].
 - eapply ArithmeticEnvironmentMapShift.through_shifts;[eapply core;apply under;exact PM|apply under;exact PK|apply under;exact PP|apply under;exact PX|].
   eapply and_left;eapply and_right;apply here.
Defined.
End ArithmeticEnvironmentAlignmentShiftBase.
Print Assumptions ArithmeticEnvironmentAlignmentShiftBase.base_value.

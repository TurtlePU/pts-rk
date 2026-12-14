(** Identity and environment-shift uniqueness determine actual Push outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticIdentityEnvironmentFunctionality ArithmeticEnvironmentShiftFunctionality ArithmeticPushFunctionSyntax ArithmeticPushEnvironmentViews.
Module ArithmeticPushEnvironmentValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticPushFunctionSyntax.ArithmeticPushFunctionSyntax ArithmeticPushEnvironmentViews.ArithmeticPushEnvironmentViews.
Definition base_value G B W R T n u E H
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HI:derives G (fact T (Succ W) Identity [n;E]))
  (HH:derives G (fact T (Succ W) Push [Zero;n;u;H])) : derives G (Eq H (binary GExtend E u)).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 1 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 1 W G _ HI) as PI;unfold raise in PI;rewrite fact_rename in PI;cbn [map] in PI.
  pose proof (base_view G W R (Succ B) T n u H HM HH) as HV.
  unfold base_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite binary_rename.
  eapply transitivity;[eapply and_left;apply here|].
  apply binary_equal;[|apply eq_reflexivity].
  eapply ArithmeticIdentityEnvironmentFunctionality.identity_unique;
    [apply under;exact PR|apply under;exact PM|eapply and_right;apply here|apply under;exact PI].
Defined.
Definition successor_value G B W R T m n u E F H
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HU:derives G (unique W T n u m))
  (HP:derives G (fact T (Succ W) Push [m;n;u;E]))
  (HS:derives G (fact T (Succ W) EnvShift [E;F]))
  (HH:derives G (fact T (Succ W) Push [Succ m;n;u;H])) :
  derives G (Eq H (binary GExtend F (unary TVar (nc 0)))).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HU) as PU;unfold raise in PU;rewrite unique_rename in PU.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite fact_rename in PP;cbn [map] in PP.
  pose proof (push 2 W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (successor_view G W R (Succ B) T m n u H HM HH) as HV.
  unfold node_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>assert (EE:derives C (Eq (up 2 E) (Var 1))) end.
  { eapply apply_unique;[apply under;exact PU|apply under;exact PP|].
    eapply and_left;eapply and_right;apply here. }
  eapply transitivity;[eapply and_left;apply here|].
  apply binary_equal;[|apply eq_reflexivity].
  apply symmetry;eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;
    [apply under;exact PR|apply under;exact PM|apply under;exact PS|].
  eapply transport;[|eapply and_right;eapply and_right;apply here].
  split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition base_equal G B W R T n u E F
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HE:derives G (fact T (Succ W) Push [Zero;n;u;E]))
  (HF:derives G (fact T (Succ W) Push [Zero;n;u;F])) : derives G (Eq E F).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 1 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 1 W G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  pose proof (base_view G W R (Succ B) T n u E HM HE) as HV.
  unfold base_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula].
  eapply transitivity;[eapply and_left;apply here|apply symmetry].
  eapply base_value;
    [apply under;exact PR|apply under;exact PM|eapply and_right;apply here|apply under;exact PF].
Defined.
Definition successor_equal G B W R T m n u E F
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HU:derives G (unique W T n u m))
  (HE:derives G (fact T (Succ W) Push [Succ m;n;u;E]))
  (HF:derives G (fact T (Succ W) Push [Succ m;n;u;F])) : derives G (Eq E F).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HU) as PU;unfold raise in PU;rewrite unique_rename in PU.
  pose proof (push 2 W G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  pose proof (successor_view G W R (Succ B) T m n u E HM HE) as HV.
  unfold node_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula].
  eapply transitivity;[eapply and_left;apply here|apply symmetry].
  eapply successor_value;
    [apply under;exact PR|apply under;exact PM|apply under;exact PU|eapply and_left;eapply and_right;apply here|
     eapply and_right;eapply and_right;apply here|apply under;exact PF].
Defined.
End ArithmeticPushEnvironmentValues.
Print Assumptions ArithmeticPushEnvironmentValues.base_equal.
Print Assumptions ArithmeticPushEnvironmentValues.successor_equal.

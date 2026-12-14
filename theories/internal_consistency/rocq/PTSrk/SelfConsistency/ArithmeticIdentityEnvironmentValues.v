(** Unique parent identities and actual Shift determine the next identity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticNumericFunctionSyntax ArithmeticIdentityEnvironmentViews ArithmeticEnvironmentShiftFunctionality.
Module ArithmeticIdentityEnvironmentValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticNumericFunctionSyntax.ArithmeticNumericFunctionSyntax ArithmeticIdentityEnvironmentViews.ArithmeticIdentityEnvironmentViews.
Definition use_unique G W T n E F (HU:derives G (unique W T (Succ W) (slot Identity) n))
  (HE:derives G (fact T (Succ W) Identity [n;E]))
  (HF:derives G (fact T (Succ W) Identity [n;F])) : derives G (Eq E F).
Proof.
  eapply apply_unique;[exact HU| | |exact HE|exact HF].
  - apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot Identity) [n;E] 1 HE).
  - apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot Identity) [n;F] 1 HF).
Defined.
Definition successor_value G B W R T n E F H
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HU:derives G (unique W T (Succ W) (slot Identity) n))
  (HP:derives G (fact T (Succ W) Identity [n;E]))
  (HS:derives G (fact T (Succ W) EnvShift [E;F]))
  (HH:derives G (fact T (Succ W) Identity [Succ n;H])) :
  derives G (Eq H (binary GExtend F (unary TVar (nc 0)))).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HU) as PU;unfold raise in PU;rewrite unique_rename in PU.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite fact_rename in PP;cbn [map] in PP.
  pose proof (push 2 W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (successor_view G W R (Succ B) T n H HM HH) as HV.
  unfold result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>assert (EE:derives C (Eq (up 2 E) (Var 1))) end.
  { eapply use_unique;[apply under;exact PU|apply under;exact PP|].
    eapply and_left;eapply and_right;apply here. }
  eapply transitivity;[eapply and_left;apply here|].
  apply binary_equal;[|apply eq_reflexivity].
  apply symmetry;eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;
    [apply under;exact PR|apply under;exact PM|apply under;exact PS|].
  eapply transport;[|eapply and_right;eapply and_right;apply here].
  split;[apply symmetry;exact EE|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticIdentityEnvironmentValues.
Print Assumptions ArithmeticIdentityEnvironmentValues.successor_value.

(** Original annotated substitution commutes with insertion above its cut.
    EA constructs and eliminates the larger model needed by the binder proof;
    no additional semantic model is a premise of this theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticInterchangeCarrier ArithmeticShiftSubstitution
  ArithmeticOriginalModelExistence.
Module ArithmeticSubstitutionCommutation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticInterchangeCarrier.ArithmeticInterchangeCarrier.
Definition shift_substitute G B S j k u v t s x h y (HM:derives G (model B S (Succ B)))
  (HK:derives G (Le j k)) (HS:derives G (fact S (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HV:derives G (fact S (Succ B) Shift [k;u;v]))
  (HH:derives G (fact S (Succ B) Shift [Succ k;t;h]))
  (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HK) as PK.
  pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (renaming _ _ Datatypes.S HX) as PX;rewrite fact_rename in PX;cbn [map] in PX.
  pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite fact_rename in PV;cbn [map] in PV.
  pose proof (renaming _ _ Datatypes.S HH) as PH;rewrite fact_rename in PH;cbn [map rename_term] in PH.
  pose proof (renaming _ _ Datatypes.S HY) as PY;rewrite fact_rename in PY;cbn [map] in PY.
  eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (limit B) (Succ (limit B)))|].
  eapply ArithmeticShiftSubstitution.original_square;
    [apply under;exact PM|eapply and_right;apply here| |apply under;exact PK|apply under;exact PS|
      apply under;exact PX|apply under;exact PV|apply under;exact PH|apply under;exact PY].
  unfold shift_term;rewrite limit_rename;apply reflexive.
Defined.
End ArithmeticSubstitutionCommutation.
Print Assumptions ArithmeticSubstitutionCommutation.shift_substitute.

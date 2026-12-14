(** Export constructed identities into client models by proved carrier
    inclusion, preserving both Identity and EnvScope certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions
  ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityModelSyntax
  ArithmeticTowerSyntax ArithmeticIdentityCapacity ArithmeticIdentityEnvironmentTotality.
Module ArithmeticIdentityEnvironmentExport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticIdentityEnvironmentSyntax.ArithmeticIdentityEnvironmentSyntax
  ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticIdentityCapacity.ArithmeticIdentityCapacity.
Definition certificate_inclusion G B V W R S T U n
  (MR:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model B R (Succ B) T (Succ B)))
  (MU:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model W S (Succ V) U (Succ W)))
  (CV:derives G (Le B V)) (CW:derives G (Le B W))
  (HC:derives G (certificate B T n)) : derives G (certificate W U n).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
  pose proof (renaming _ _ Datatypes.S CV) as PV;cbn [rename_formula] in PV.
  pose proof (renaming _ _ Datatypes.S CW) as PW;cbn [rename_formula] in PW.
  eapply ex_elim;[exact HC|].
  unfold shift_formula;rewrite certificate_rename.
  eapply ArithmeticIdentityEnvironmentSyntax.introduce.
  - eapply ArithmeticHereditaryCarrier.two_model_fact;
      [apply under;exact PW|apply under;exact PV|apply under;exact PR|apply under;exact PS|
       apply under;exact PT|apply under;exact PU|eapply and_left;eapply and_right;apply here].
  - eapply ArithmeticHereditaryCarrier.two_model_fact;
      [apply under;exact PW|apply under;exact PV|apply under;exact PR|apply under;exact PS|
       apply under;exact PT|apply under;exact PU|eapply and_right;eapply and_right;apply here].
Defined.
Definition package_inclusion G B V W S U n
  (MS:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V S (Succ V)))
  (MU:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model W S (Succ V) U (Succ W)))
  (CV:derives G (Le B V)) (CW:derives G (Le B W))
  (HP:derives G (package B n)) : derives G (certificate W U n).
Proof.
  pose proof (push 2 (capacity (Succ B)) G _ MS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (push 2 (capacity (Succ B)) G _ MU) as PU;unfold raise in PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
  pose proof (push 2 (capacity (Succ B)) G _ CV) as PV;unfold raise in PV;cbn [rename_formula] in PV.
  pose proof (push 2 (capacity (Succ B)) G _ CW) as PW;unfold raise in PW;cbn [rename_formula] in PW.
  unfold package in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
  unfold raise;rewrite certificate_rename.
  eapply certificate_inclusion;
    [eapply and_left;apply here|apply under;exact PS|eapply and_left;eapply and_right;apply here|
     apply under;exact PU|apply under;exact PV|apply under;exact PW|eapply and_right;eapply and_right;apply here].
Defined.
Definition supplied_identity G h M b T n B V W S U
  (HS:derives G (segment h M b T)) (HN:derives G (Le (address n) h))
  (HD:derives G (entry T b n B))
  (MS:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V S (Succ V)))
  (MU:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model W S (Succ V) U (Succ W)))
  (CV:derives G (Le B V)) (CW:derives G (Le B W)) : derives G (certificate W U n).
Proof.
  eapply package_inclusion;[exact MS|exact MU|exact CV|exact CW|].
  exact (ArithmeticIdentityEnvironmentTotality.package_at G h M b T n B HS HN HD).
Defined.
End ArithmeticIdentityEnvironmentExport.
Print Assumptions ArithmeticIdentityEnvironmentExport.package_inclusion.
Print Assumptions ArithmeticIdentityEnvironmentExport.supplied_identity.

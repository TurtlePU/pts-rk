(** The identity environment keeps its data-dependent witness bound when transported to a larger worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticElementaryIdentityModels ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticOrderDeductions ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions
  ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityModelSyntax
  ArithmeticTowerSyntax ArithmeticIdentityCapacity ArithmeticIdentityEnvironmentTotality.
Module ArithmeticFusedFlatIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticIdentityEnvironmentSyntax.ArithmeticIdentityEnvironmentSyntax
  ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticIdentityCapacity.ArithmeticIdentityCapacity.
Definition small d W T n:=BEx d (And (ArithmeticCheckerFacts.fact (shift_term T) (Succ (shift_term W)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [shift_term n;Var 0]) (ArithmeticCheckerFacts.fact (shift_term T) (Succ (shift_term W)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [shift_term n;shift_term n;Var 0])).
Lemma small_ren d W T n f:rename_formula f (small d W T n)=small (rename_term f d) (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold small,BEx;cbn [rename_formula rename_term];rewrite !ArithmeticCheckerFacts.fact_rename,!ArithmeticFormulaActions.rename_shift;
 cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition introduce G d W T n E (B:derives G (Le E d)) (I:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.Identity [n;E]))
 (S:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.EnvScope [n;n;E])):derives G (small d W T n).
Proof. eapply (ex_intro _ _ E);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite !ArithmeticCheckerFacts.fact_subst;cbn [map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;apply and_intro;[exact B|apply and_intro;assumption]. Qed.
Definition certificate_inclusion G B V W R S T U n
  (MR:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model B R (Succ B) T (Succ B)))
  (MU:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model W S (Succ V) U (Succ W)))
  (CV:derives G (Le B V)) (CW:derives G (Le B W))
  (HC:derives G (certificate B T n)) : derives G (small B W U n).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
  pose proof (renaming _ _ Datatypes.S CV) as PV;cbn [rename_formula] in PV.
  pose proof (renaming _ _ Datatypes.S CW) as PW;cbn [rename_formula] in PW.
  eapply ex_elim;[exact HC|].
  unfold shift_formula;rewrite small_ren.
  eapply (introduce _ _ _ _ _ (Var 0)).
  - eapply and_left;apply here.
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
  (HP:derives G (package B n)) : derives G (small B W U n).
Proof.
  pose proof (push 2 (capacity (Succ B)) G _ MS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (push 2 (capacity (Succ B)) G _ MU) as PU;unfold raise in PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
  pose proof (push 2 (capacity (Succ B)) G _ CV) as PV;unfold raise in PV;cbn [rename_formula] in PV.
  pose proof (push 2 (capacity (Succ B)) G _ CW) as PW;unfold raise in PW;cbn [rename_formula] in PW.
  unfold package in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
  unfold raise;rewrite small_ren.
  eapply certificate_inclusion;
    [eapply and_left;apply here|apply under;exact PS|eapply and_left;eapply and_right;apply here|
     apply under;exact PU|apply under;exact PV|apply under;exact PW|eapply and_right;eapply and_right;apply here].
Defined.
Definition at_size G d B W R T n
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CB:derives G (Le (ArithmeticVariableListBounds.limit d) B)) (CW:derives G (Le (ArithmeticVariableListBounds.limit d) W)) (H:derives G (Le n d)):
 derives G (small (ArithmeticVariableListBounds.limit d) W T n).
Proof. eapply package_inclusion;[exact MR|exact MT|exact CB|exact CW|].
 apply ArithmeticElementaryIdentityModels.construct, ArithmeticElementaryIdentityExport.limit_monotone;exact H. Qed.
End ArithmeticFusedFlatIdentity.
Print Assumptions ArithmeticFusedFlatIdentity.at_size.

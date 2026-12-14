(** Actual bounded induction for finite-environment lookup functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupViews ArithmeticEnvironmentLookupSyntax.
Module ArithmeticEnvironmentLookupFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupViews.ArithmeticEnvironmentLookupViews
  ArithmeticEnvironmentLookupSyntax.ArithmeticEnvironmentLookupSyntax.
Definition clause (step:bool):=if step then get_successor else get_zero.
Definition index (step:bool):=if step then Succ (Var 2) else Zero.
Definition output (step:bool):=if step then Var 3 else Var 1.
Lemma head_exact step : ArithmeticHornProofs.ArithmeticHornProofs.head (body (clause step))=
  query EnvGet [binary GExtend (Var 0) (Var 1);index step;output step].
Proof. destruct step;reflexivity. Qed.
Lemma three t : shift_term (shift_term (shift_term t))=up 3 t.
Proof. unfold shift_term,up;rewrite !rename_term_comp;reflexivity. Qed.
Definition point_case G step W R d T x k u v (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HK:derives G (fact T (Succ W) EnvGet [x;k;v])) :
  branch (clause step) G W R d T (Succ W) (query EnvGet [x;k;u]) (Eq u v).
Proof.
  unfold branch;set (m:=local_count (body (clause step))) in *.
  pose proof (push m W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push m W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push m W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [x;k;u] 0 (head_exact step) (here _ _)) as HE;
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [x;k;u] 1 (head_exact step) (here _ _)) as HI;
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [x;k;u] 2 (head_exact step) (here _ _)) as HU;
    assert (HO:derives C (fact (up m T) (Succ (up m W)) EnvGet
      [binary GExtend (Var 0) (Var 1);index step;up m v]))
      by (eapply transport;[|apply under;exact PK];split;[apply symmetry;exact HE|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]);
    assert (EQ:derives C (Eq (output step) (up m v)))
  end.
  { destruct step.
    - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
      match goal with |-derives ?C _=>
        pose proof (recursive_premise C get_successor R d T (Succ W) (query EnvGet [x;k;u])
          0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC end.
      eapply prior_unique;[apply under;exact PP| |exact HC|].
      + eapply right_equality;[exact HE|apply first_bound].
      + eapply successor_view;[apply under;exact PM|exact HO].
    - apply symmetry;eapply zero_value;[apply under;exact PM|exact HO]. }
  eapply transitivity;[apply symmetry;exact HU|exact EQ].
Defined.
Definition point_step G W R d T x k u v (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HF:derives G (fact T (Succ W) EnvGet [x;k;u]))
  (HK:derives G (fact T (Succ W) EnvGet [x;k;v])) : derives G (Eq u v).
Proof. eapply cases;[|exact HM|exact HF].
  split;[exact (point_case G false W R d T x k u v HM HP HK)|].
  split;[exact (point_case G true W R d T x k u v HM HP HK)|exact tt]. Defined.
Definition at_step G W R d T x (HM:derives G (model W R d T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x)) : derives G (at_code W T (Succ W) x).
Proof.
  pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 3 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_code,unique;rewrite !three.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_unique G W R d T (HM:derives G (model W R d T (Succ W))) :
  derives G (All (property W T (Succ W))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T (Succ W))) end.
  apply here.
Defined.
Definition lookup_unique G W R d T E i u v (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) EnvGet [E;i;u]))
  (HK:derives G (fact T (Succ W) EnvGet [E;i;v])) : derives G (Eq u v).
Proof.
  pose proof (all_elim G _ E (all_unique G W R d T HM)) as HU;rewrite property_inst in HU.
  eapply at_unique;[exact HU|exact HF|exact HK].
Defined.
End ArithmeticEnvironmentLookupFunctionality.
Print Assumptions ArithmeticEnvironmentLookupFunctionality.all_unique.
Print Assumptions ArithmeticEnvironmentLookupFunctionality.lookup_unique.

(** Complete bounded induction: every accepted environment lookup preserves
    the actual external fact stored by the finite entry invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantViews ArithmeticInvariantLookupSyntax.
Module ArithmeticInvariantLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentLookupFunctionality.ArithmeticEnvironmentLookupFunctionality
  ArithmeticInvariantLookupSyntax.ArithmeticInvariantLookupSyntax.
Definition point_case G step op W S m L R d A T E n i u
  (HM:derives G (ArithmeticHereditaryFacts.model W S m T (Succ W)))
  (HA:derives G (ArithmeticEnvironmentInvariantProgram.model op L R d A (Succ L)))
  (HP:derives G (before (property op W L R d A T) E))
  (HS:derives G (fact A (Succ L) Context [n;E])) :
  branch (clause step) G W S m T (Succ W) (query EnvGet [E;i;u]) (fact R d op [n;u]).
Proof.
  unfold branch;set (k:=local_count (body (clause step))) in *.
  pose proof (push k W G _ HA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push k W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push k W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  unfold raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) S m T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 0 (head_exact step) (here _ _)) as HE;
    pose proof (argument C (clause step) S m T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 2 (head_exact step) (here _ _)) as HU;
    assert (HI:derives C (ArithmeticEnvironmentInvariantProgram.fact (up k A) (Succ (up k L)) (up k n)
      (binary GExtend (Var 0) (Var 1)))) by
      (eapply transport;[|apply under;exact PS];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]);
    pose proof (ArithmeticEnvironmentInvariantViews.extension_view C op (up k L) (up k R) (up k d)
      (up k A) (Succ (up k L)) (up k n) (Var 0) (Var 1) (under _ _ _ PA) HI) as HV end.
  cbn [nth] in HE,HU.
  destruct step.
  - cbn [clause index output] in *;unfold k in *;cbn [local_count] in *.
    match goal with |-derives ?C _=>
      pose proof (recursive_premise C get_successor S m T (Succ W) (query EnvGet [E;i;u])
        0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
      assert (HD:derives C (fact (up 4 R) (up 4 d) op [up 4 n;Var 3])) end.
    { eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]|
        eapply and_left;exact HV|exact HC]. }
    eapply transport;[|exact HD];split;[apply eq_reflexivity|split;[exact HU|exact tt]].
  - cbn [clause index output] in *;unfold k in *;cbn [local_count] in *.
    eapply transport;[|eapply and_right;exact HV];split;[apply eq_reflexivity|split;[exact HU|exact tt]].
Defined.
Definition point_step G op W S m L R d A T E n i u
  (HM:derives G (ArithmeticHereditaryFacts.model W S m T (Succ W)))
  (HA:derives G (ArithmeticEnvironmentInvariantProgram.model op L R d A (Succ L)))
  (HP:derives G (before (property op W L R d A T) E))
  (HS:derives G (fact A (Succ L) Context [n;E]))
  (HL:derives G (fact T (Succ W) (slot EnvGet) [E;i;u])) : derives G (fact R d op [n;u]).
Proof. eapply ArithmeticHereditaryFacts.cases;[|exact HM|exact HL].
  split;[exact (point_case G false op W S m L R d A T E n i u HM HA HP HS)|].
  split;[exact (point_case G true op W S m L R d A T E n i u HM HA HP HS)|exact tt]. Defined.
Definition at_step G op W S m L R d A T E
  (HM:derives G (ArithmeticHereditaryFacts.model W S m T (Succ W)))
  (HA:derives G (ArithmeticEnvironmentInvariantProgram.model op L R d A (Succ L)))
  (HP:derives G (before (property op W L R d A T) E)) : derives G (at_code op W L R d A T E).
Proof.
  pose proof (push 3 (Add W L) G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
  pose proof (push 3 (Add W L) G _ HA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 3 (Add W L) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_code,alls;cbn [alls];unfold point.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PM|relax PA|relax PP|apply under,here|apply here].
Defined.
Definition all_entries G op W S m L R d A T
  (HM:derives G (ArithmeticHereditaryFacts.model W S m T (Succ W)))
  (HA:derives G (ArithmeticEnvironmentInvariantProgram.model op L R d A (Succ L))) :
  derives G (All (property op W L R d A T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PA|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property op W L R d A T)) end.
  apply here.
Defined.
Definition lookup_entry G op W S m L R d A T E n i u
  (HM:derives G (ArithmeticHereditaryFacts.model W S m T (Succ W)))
  (HA:derives G (ArithmeticEnvironmentInvariantProgram.model op L R d A (Succ L)))
  (HS:derives G (fact A (Succ L) Context [n;E]))
  (HL:derives G (fact T (Succ W) (slot EnvGet) [E;i;u])) : derives G (fact R d op [n;u]).
Proof.
  pose proof (all_elim G _ E (all_entries G op W S m L R d A T HM HA)) as H;rewrite property_inst in H.
  exact (use_at G op W L R d A T E n i u H HS HL).
Defined.
End ArithmeticInvariantLookup.
Print Assumptions ArithmeticInvariantLookup.all_entries.
Print Assumptions ArithmeticInvariantLookup.lookup_entry.

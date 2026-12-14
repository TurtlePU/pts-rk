(** Complete bounded induction: every accepted environment lookup preserves
    the actual external fact stored by the finite entry invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupFunctionality ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentViews ArithmeticVariableLookupSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalInjectivity ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticSuccessorDeductions.

From PTSrk.SelfConsistency Require Import ArithmeticVariableLookupValues ArithmeticVariableIdentity ArithmeticVariableEnvironmentBounds.

Module ArithmeticVariableLookup.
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
  ArithmeticVariableLookupSyntax.ArithmeticVariableLookupSyntax.
Import ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition point_case G step B W L R A T E i j a u
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HP:derives G (before (property B W L R A T) E))
  (HS:derives G (fact A (Succ L) Context [i;E]))
  (HN:derives G (fact R (Succ B) Natural [a;Add i j])) :
  branch (clause step) G W R (Succ B) T (Succ W) (query EnvGet [E;j;u]) (Eq u (unary TVar a)).
Proof.
  unfold branch;set (k:=local_count (body (clause step))) in *.
  pose proof (push k W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push k W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push k W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push k W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (push k W G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
  unfold raise;cbn [rename_formula];rewrite ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;j;u] 0 (head_exact step) (here _ _)) as HE;
    pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;j;u] 1 (head_exact step) (here _ _)) as HJ;
    pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;j;u] 2 (head_exact step) (here _ _)) as HU;
    assert (HI:derives C (ArithmeticVariableEnvironmentProgram.fact (up k A) (Succ (up k L)) (up k i)
      (binary GExtend (Var 0) (Var 1)))) by
      (eapply transport;[|apply under;exact PS];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]);
    assert (NN:derives C (fact (up k R) (Succ (up k B)) Natural [up k a;Add (up k i) (index step)])) by
      (eapply transport;[|apply under;exact PN];split;[apply eq_reflexivity|split;[apply addition_right,symmetry;exact HJ|exact tt]]) end.
  cbn [nth] in HE,HJ,HU.
  eapply transitivity;[apply symmetry;exact HU|].
  destruct step.
  - cbn [clause index output] in *;unfold k in *;cbn [local_count] in *.
    match goal with |-derives ?C _=>
      pose proof (recursive_premise C get_successor R (Succ B) T (Succ W) (query EnvGet [E;j;u])
        0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HL end.
    eapply ArithmeticVariableLookupValues.successor_value;[apply under;exact PA| |exact HI|exact HL|exact NN].
    eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]].
  - cbn [clause index output] in *;unfold k in *;cbn [local_count] in *.
    eapply ArithmeticVariableLookupValues.zero_value;[apply under;exact PR|apply under;exact PA|exact HI|exact NN].
Defined.
Definition point_step G B W L R A T E i j a u
  (MR:derives G (model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HP:derives G (before (property B W L R A T) E))
  (HS:derives G (fact A (Succ L) Context [i;E]))
  (HL:derives G (fact T (Succ W) (slot EnvGet) [E;j;u]))
  (HN:derives G (fact R (Succ B) Natural [a;Add i j])) : derives G (Eq u (unary TVar a)).
Proof. eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HL].
  split;[exact (point_case G false B W L R A T E i j a u MR MA HP HS HN)|].
  split;[exact (point_case G true B W L R A T E i j a u MR MA HP HS HN)|exact tt]. Defined.
Definition at_step G B W L R A T E
  (MR:derives G (model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HP:derives G (before (property B W L R A T) E)) : derives G (at_code B W L R A T E).
Proof.
  pose proof (push 4 (capacity B W L) G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 4 (capacity B W L) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 4 (capacity B W L) G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 4 (capacity B W L) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PT|relax PA|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_entries G B W L R A T
  (MR:derives G (model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L))) :
  derives G (All (property B W L R A T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PT|apply under;exact PA|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property B W L R A T)) end.
  apply here.
Defined.
Definition lookup_entry G B W L R A T E i j a u
  (MR:derives G (model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HS:derives G (fact A (Succ L) Context [i;E]))
  (HL:derives G (fact T (Succ W) (slot EnvGet) [E;j;u]))
  (HN:derives G (fact R (Succ B) Natural [a;Add i j])) : derives G (Eq u (unary TVar a)).
Proof.
  pose proof (all_elim G _ E (all_entries G B W L R A T MR MT MA)) as H;rewrite property_inst in H.
  exact (use_at G B W L R A T E i j a u H HS HL HN).
Defined.
Definition identity_lookup G B W L R A T n E j a u
  (MR:derives G (model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HC:derives G (ArithmeticVariableEnvironmentBounds.cover B W L))
  (HZ:derives G (Le (invoke Natural [Zero;Zero]) B))
  (HI:derives G (fact T (Succ W) (slot Identity) [n;E]))
  (HL:derives G (fact T (Succ W) (slot EnvGet) [E;j;u]))
  (HN:derives G (fact R (Succ B) Natural [a;j])) : derives G (Eq u (unary TVar a)).
Proof.
  eapply (lookup_entry G B W L R A T E Zero j a u);[exact MR|exact MT|exact MA| |exact HL|].
  - exact (ArithmeticVariableIdentity.from_bounds G B W L R A T n E MR MA MT HC HZ HI).
  - eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[apply symmetry,left_zero|exact tt]].
Defined.
End ArithmeticVariableLookup.
Print Assumptions ArithmeticVariableLookup.all_entries.
Print Assumptions ArithmeticVariableLookup.lookup_entry.
Print Assumptions ArithmeticVariableLookup.identity_lookup.

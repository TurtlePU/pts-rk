(** Inversion of the actual consecutive-variable list certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticVariableEnvironmentProgram.
Module ArithmeticVariableEnvironmentViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticVariableEnvironmentProgram.ArithmeticVariableEnvironmentProgram.
Definition point R d T h i E u a:=And (Eq u (unary TVar a))
  (And (fact T h (Succ i) E) (ArithmeticCheckerFacts.fact R d Natural [a;i])).
Definition result W R d T h i E u:=exists_block 1 W
  (point (up 1 R) (up 1 d) (up 1 T) (up 1 h) (up 1 i) (up 1 E) (up 1 u) (Var 0)).
Lemma point_bounded R d T h i E u a : bounded (point R d T h i E u a).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Lemma result_bounded W R d T h i E u : bounded (result W R d T h i E u).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,point_bounded. Qed.
Lemma point_rename R d T h i E u a f : rename_formula f (point R d T h i E u a)=
  point (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f h) (rename_term f i)
    (rename_term f E) (rename_term f u) (rename_term f a).
Proof. unfold point;cbn [rename_formula rename_term];rewrite unary_rename,fact_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_subst R d T h i E u a s : subst_formula s (point R d T h i E u a)=
  point (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s h) (subst_term s i)
    (subst_term s E) (subst_term s u) (subst_term s a).
Proof. unfold point;cbn [subst_formula subst_term];rewrite fact_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma result_rename W R d T h i E u f : rename_formula f (result W R d T h i E u)=
  result (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f h)
    (rename_term f i) (rename_term f E) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma result_subst W R d T h i E u s : subst_formula s (result W R d T h i E u)=
  result (subst_term s W) (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s h)
    (subst_term s i) (subst_term s E) (subst_term s u).
Proof. unfold result;rewrite block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G W R d T h i E u a (BA:derives G (Le a W))
  (HE:derives G (Eq u (unary TVar a))) (HP:derives G (fact T h (Succ i) E))
  (HN:derives G (ArithmeticCheckerFacts.fact R d Natural [a;i])) : derives G (result W R d T h i E u).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>a)).
  - intros [|z] Hz;try lia;exact BA.
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition empty_case G W R d T h i E u A :
  branch empty_rule G W R d T h (query i (binary GExtend E u)) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C empty_rule R d T h Context
    [Var 0;atom GEmpty] [i;binary GExtend E u] 1 eq_refl (here _ _)) as HE end.
  cbn [nth] in HE;unfold up in HE;rewrite binary_rename in HE.
  eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact HE].
Defined.
Definition extension_case G W R d T h i E u :
  branch extension_rule G W R d T h (query i (binary GExtend E u)) (result W R d T h i E u).
Proof.
  unfold branch,raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C extension_rule R d T h Context
      [Var 0;binary GExtend (Var 1) (unary TVar (Var 2))] [i;binary GExtend E u] 0 eq_refl (here _ _)) as HI;
    pose proof (argument C extension_rule R d T h Context
      [Var 0;binary GExtend (Var 1) (unary TVar (Var 2))] [i;binary GExtend E u] 1 eq_refl (here _ _)) as HE;
    pose proof (recursive_premise C extension_rule R d T h (query i (binary GExtend E u))
      0 Context [Succ (Var 0);Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
    pose proof (external_premise C extension_rule R d T h (query i (binary GExtend E u))
      0 Natural [Var 2;Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
  cbn [nth] in HI,HE;unfold up in HE;rewrite binary_rename in HE.
  eapply introduce;[apply under;exact (variable_bound 3 W G 2 ltac:(lia))| | |].
  - apply symmetry;eapply binary_second;exact HE.
  - unfold fact;eapply transport;[|exact HP];split;[apply successor;exact HI|split;[eapply binary_first;exact HE|exact tt]].
  - eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact HI|exact tt]].
Defined.
Definition extension_view G W R d T h i E u (HM:derives G (model W R d T h))
  (HF:derives G (fact T h i (binary GExtend E u))) : derives G (result W R d T h i E u).
Proof. eapply cases;[|exact HM|exact HF].
  split;[eapply empty_case|split;[apply extension_case|exact tt]]. Defined.
End ArithmeticVariableEnvironmentViews.
Print Assumptions ArithmeticVariableEnvironmentViews.extension_view.

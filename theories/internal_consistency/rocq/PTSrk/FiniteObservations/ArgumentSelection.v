(** Select an argument subproof at an arbitrary domain token. This bounded
    induction is the variable case in forward beta transport. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHornProofs ArithmeticClauseFormula ArithmeticFactTransport ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainDeductions ArithmeticScopeConstructors
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticBoundedDigits
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticPositiveClosureSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation sh := shift_term.

Definition found V H a E t q := BEx V
  (fact (sh H) (Succ (sh V)) Tree [sh a;sh E;sh t;sh q;Var 0]).
Definition point V H a E t q xs ds := Imp (fact H (Succ V) Maximum [xs;q])
  (Imp (fact H (Succ V) Children [a;E;t;xs;ds]) (found V H a E t q)).
Definition at_list V H a E t q ds := BAll V
  (point (sh V) (sh H) (sh a) (sh E) (sh t) (sh q) (Var 0) (sh ds)).
Definition property V H a E t q := at_list (sh V) (sh H) (sh a) (sh E) (sh t) (sh q) (Var 0).

Lemma found_rename V H a E t q f : rename_formula f (found V H a E t q) =
 found (rename_term f V) (rename_term f H) (rename_term f a) (rename_term f E) (rename_term f t) (rename_term f q).
Proof.
  unfold found,BEx; cbn [rename_formula]; rewrite fact_rename; cbn [map rename_term];
    now rewrite !ArithmeticFormulaActions.rename_shift.
Qed.
Lemma found_subst V H a E t q f : subst_formula f (found V H a E t q) =
 found (subst_term f V) (subst_term f H) (subst_term f a) (subst_term f E) (subst_term f t) (subst_term f q).
Proof.
  unfold found,BEx; cbn [subst_formula]; rewrite fact_subst; cbn [map subst_term];
    now rewrite !ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma at_rename V H a E t q ds f : rename_formula f (at_list V H a E t q ds) =
 at_list (rename_term f V) (rename_term f H) (rename_term f a) (rename_term f E)
   (rename_term f t) (rename_term f q) (rename_term f ds).
Proof.
  unfold at_list,BAll,point; cbn [rename_formula]; rewrite !fact_rename,found_rename;
    cbn [map rename_term]; now rewrite !ArithmeticFormulaActions.rename_shift.
Qed.
Lemma at_subst V H a E t q ds f : subst_formula f (at_list V H a E t q ds) =
 at_list (subst_term f V) (subst_term f H) (subst_term f a) (subst_term f E)
   (subst_term f t) (subst_term f q) (subst_term f ds).
Proof.
  unfold at_list,BAll,point; cbn [subst_formula]; rewrite !fact_subst,found_subst;
    cbn [map subst_term]; now rewrite !ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma inst_property V H a E t q ds : inst ds (property V H a E t q) = at_list V H a E t q ds.
Proof. unfold inst,property; rewrite at_subst,!instantiate_shift_term; reflexivity. Qed.
Lemma property_rename V H a E t q f : rename_formula (lift_rename f) (property V H a E t q) =
 property (rename_term f V) (rename_term f H) (rename_term f a) (rename_term f E) (rename_term f t) (rename_term f q).
Proof. unfold property; rewrite at_rename,!ArithmeticFormulaActions.rename_shift; reflexivity. Qed.
Lemma model_rename V R m H f : rename_formula f (ObservationProgram.model V R m H) =
 ObservationProgram.model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f H).
Proof.
  unfold ObservationProgram.model; rewrite ArithmeticPositiveClosureSyntax.least_rename,
    (operator_rename ObservationProgram.program V R m f); reflexivity.
Qed.

Definition offer G V H a E t q d (F : derives G (observes V H a E t q d)) :
  derives G (found V H a E t q).
Proof.
  apply (ex_intro _ _ d); unfold inst; cbn [subst_formula]; rewrite fact_subst.
  cbn [map subst_term replace_zero]; rewrite !instantiate_shift_term; apply and_intro; [|exact F].
  apply reflects; exact (field_bound _ _ _ _ [a;E;t;q;d] 4 F).
Defined.
Definition use_list G V H a E t q xs ds (A : derives G (at_list V H a E t q ds))
 (L : derives G (fact H (Succ V) Maximum [xs;q]))
 (D : derives G (fact H (Succ V) Children [a;E;t;xs;ds])) :
 derives G (found V H a E t q).
Proof.
  pose proof (all_elim _ _ xs A) as P; unfold inst,point in P; cbn [subst_formula] in P.
  rewrite !fact_subst,found_subst in P; cbn [map subst_term replace_zero] in P;
    rewrite !instantiate_shift_term in P.
  eapply imp_elim; [eapply imp_elim; [eapply imp_elim; [exact P|]|exact L]|exact D].
  apply reflects; exact (field_bound _ _ _ _ [xs;q] 0 L).
Defined.

Local Ltac lift_data count bound H :=
  let D := fresh H in pose proof (ArithmeticBoundedQuantifierBlocks.push count bound _ _ H) as D;
  unfold raise in D;
  rewrite ?model_rename, ?fact_rename, ?before_rename, ?property_rename in D;
  cbn [map rename_term] in D; clear H; rename D into H.
Local Ltac child_row k op xs :=
  lazymatch goal with
  | |- derives (matrix ?r ?R ?m ?H ?n ?call :: ?C) _ =>
    eapply (recursive_premise _ r R m H n call k op xs); [cbn; lia|reflexivity|apply here]
  end.

Definition select_step G V R m H a E t q xs ds
 (M : derives G (ObservationProgram.model V R m H))
 (P : derives G (before (property V H a E t q) ds))
 (L : derives G (fact H (Succ V) Maximum [xs;q]))
 (D : derives G (fact H (Succ V) Children [a;E;t;xs;ds])) :
 derives G (found V H a E t q).
Proof.
  eapply (cases_for _ _ args_group); [exact M|exact D|].
  cbn [ObservationCases.args branches]; split; [|split; [|exact tt]].
  - lift_data 3 V M. lift_data 3 V L. unfold branch; apply false_elim.
    eapply empty_absurd; [apply under; exact M|].
    eapply (ArithmeticFactTransport.transport _ _ _ _ [rename_term (fun i=>3+i) xs;rename_term (fun i=>3+i) q]);
      [split; [apply symmetry; read_field 3|split; [apply eq_reflexivity|exact tt]]|apply under; exact L].
  - lift_data 7 V M. lift_data 7 V P. lift_data 7 V L.
    unfold branch,raise; rewrite found_rename.
    set (f := fun i => 7+i).
    match goal with |- derives ?C _ =>
      assert (member_here : derives C (fact (rename_term f H) (Succ (rename_term f V))
        Maximum [pair_term (Var 3) (Var 4);rename_term f q])) end.
    { eapply (ArithmeticFactTransport.transport _ _ _ _ [rename_term f xs;rename_term f q]);
      [split; [apply symmetry; read_field 3|split; [apply eq_reflexivity|exact tt]]|apply under;exact L]. }
    match goal with |- derives ?C _ =>
      assert (head_proof : derives C (fact (rename_term f H) (Succ (rename_term f V)) Tree
        [rename_term f a;rename_term f E;rename_term f t;Var 3;Var 5]));
      [eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 3;Var 5]);
        [repeat split; first [apply eq_reflexivity|read_field 0|read_field 1|read_field 2|exact tt]|
         child_row 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]]|];
      assert (tail_proof : derives C (fact (rename_term f H) (Succ (rename_term f V)) Children
        [rename_term f a;rename_term f E;rename_term f t;Var 4;Var 6]));
      [eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 4;Var 6]);
        [repeat split; first [apply eq_reflexivity|read_field 0|read_field 1|read_field 2|exact tt]|
         child_row 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]]|]
    end.
    eapply or_elim; [eapply membership; [apply under; exact M|exact member_here]| |].
    + apply (offer _ _ _ _ _ _ _ (Var 5)).
      eapply ArithmeticFactTransport.transport; [|apply under; exact head_proof].
      repeat split; first [apply eq_reflexivity|apply here|exact tt].
    + eapply use_list; [|apply here|apply under; exact tail_proof].
      rewrite <-(inst_property _ _ _ _ _ _ (Var 6)).
      eapply use_row; [do 2 apply under; exact P|].
      eapply right_equality; [apply under; read_field 4|apply ArithmeticPairDeductions.right_bound].
Defined.

Lemma list_step G V R m H a E t q ds
 (M : derives G (ObservationProgram.model V R m H)) (P : derives G (before (property V H a E t q) ds)) :
 derives G (at_list V H a E t q ds).
Proof.
  pose proof (renaming _ _ S M) as M1; rewrite model_rename in M1.
  pose proof (renaming _ _ S P) as P1; rewrite before_rename,property_rename in P1.
  apply all_intro,imp_intro,imp_intro,imp_intro; eapply select_step;
    [do 3 apply under; exact M1|do 3 apply under; exact P1|apply under,here|apply here].
Qed.

Theorem select_argument G V R m H a E t q xs ds
 (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Maximum [xs;q]))
 (D : derives G (fact H (Succ V) Children [a;E;t;xs;ds])) :
 derives G (found V H a E t q).
Proof.
  assert (AllLists : derives G (All (property V H a E t q))).
  { apply ArithmeticStrongInduction.course_of_values.
    - apply bounded_all,bounded_imp; [apply fact_bounded|].
      apply bounded_imp; [apply fact_bounded|apply bounded_ex,fact_bounded].
    - pose proof (renaming _ _ S M) as M1; rewrite model_rename in M1.
      apply all_intro,imp_intro; eapply list_step; [apply under; exact M1|].
      assert (shape : past (property V H a E t q) =
        before (property (sh V) (sh H) (sh a) (sh E) (sh t) (sh q)) (Var 0)).
      { unfold past,insert; rewrite property_rename; reflexivity. }
      rewrite <- shape; apply here. }
  pose proof (all_elim _ _ ds AllLists) as B; rewrite inst_property in B; eapply use_list; eassumption.
Qed.

Definition sentence := Nat.iter 10 All
  (Imp (ObservationProgram.model (Var 9) (Var 8) (Var 7) (Var 6))
   (Imp (fact (Var 6) (Succ (Var 9)) Maximum [Var 1;Var 2])
    (Imp (fact (Var 6) (Succ (Var 9)) Children [Var 5;Var 4;Var 3;Var 1;Var 0])
      (found (Var 9) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2))))).
Theorem universal : derives [] sentence.
Proof.
  do 10 apply all_intro; do 3 apply imp_intro; eapply select_argument;
    [do 2 apply under; apply here|apply under,here|apply here].
Qed.
Print Assumptions universal.

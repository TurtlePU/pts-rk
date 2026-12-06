(** Bounded lookup induction for arbitrary literal entry predicates. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticInvariantLookupSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point op R d A l T h n E i u:=Imp (fact A l Context [n;E])
  (Imp (fact T h Positive [E;i;u]) (fact R d op [n;u])).
Definition at_code op W L R d A T E:=alls 3 (Add W L)
  (point op (up 3 R) (up 3 d) (up 3 A) (Succ (up 3 L)) (up 3 T) (Succ (up 3 W)) (Var 2) (up 3 E) (Var 1) (Var 0)).
Definition property op W L R d A T:=at_code op (shift_term W) (shift_term L) (shift_term R) (shift_term d) (shift_term A) (shift_term T) (Var 0).
Lemma point_bounded op R d A l T h n E i u : bounded (point op R d A l T h n E i u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_bounded op W L R d A T E : bounded (at_code op W L R d A T E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename op R d A l T h n E i u f : rename_formula f (point op R d A l T h n E i u)=
  point op (rename_term f R) (rename_term f d) (rename_term f A) (rename_term f l) (rename_term f T) (rename_term f h)
    (rename_term f n) (rename_term f E) (rename_term f i) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst op R d A l T h n E i u s : subst_formula s (point op R d A l T h n E i u)=
  point op (subst_term s R) (subst_term s d) (subst_term s A) (subst_term s l) (subst_term s T) (subst_term s h)
    (subst_term s n) (subst_term s E) (subst_term s i) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename op W L R d A T E f : rename_formula f (at_code op W L R d A T E)=
  at_code op (rename_term f W) (rename_term f L) (rename_term f R) (rename_term f d) (rename_term f A) (rename_term f T) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst op W L R d A T E s : subst_formula s (at_code op W L R d A T E)=
  at_code op (subst_term s W) (subst_term s L) (subst_term s R) (subst_term s d) (subst_term s A) (subst_term s T) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst op W L R d A T E : inst E (property op W L R d A T)=at_code op W L R d A T E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename op W L R d A T f : rename_formula (lift_rename f) (property op W L R d A T)=
  property op (rename_term f W) (rename_term f L) (rename_term f R) (rename_term f d) (rename_term f A) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property op W L R d A T : past (property op W L R d A T)=
  before (property op (shift_term W) (shift_term L) (shift_term R) (shift_term d) (shift_term A) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G op W L R d A T E n i u (HU:derives G (at_code op W L R d A T E))
  (HS:derives G (fact A (Succ L) Context [n;E]))
  (HL:derives G (fact T (Succ W) Positive [E;i;u])) : derives G (fact R d op [n;u]).
Proof.
  pose (s:=fun z=>match z with 0=>u|1=>i|_=>n end).
  assert (HB:forall z,z<3->derives G (Le (s z) (Add W L))).
  { intros [|[|[|z]]] Hz;try lia;unfold s.
    - eapply transitive;[exact (reflects G _ _ (field_bound G T (Succ W) Positive [E;i;u] 2 HL))|apply extend_right].
    - eapply transitive;[exact (reflects G _ _ (field_bound G T (Succ W) Positive [E;i;u] 1 HL))|apply extend_right].
    - eapply transitive;[exact (reflects G _ _ (field_bound G A (Succ L) Context [n;E] 0 HS))|].
      eapply right_equality;[apply commutative|apply extend_right]. }
  pose proof (assigned 3 G (Add W L) _ s HB HU) as H.
  rewrite point_subst in H;cbn [subst_term] in H;rewrite !assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HS) HL).
Defined.
Definition prior_value G op W L R d A T E a (HP:derives G (before (property op W L R d A T) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code op W L R d A T a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticInvariantLookupSyntax.
Print Assumptions ArithmeticInvariantLookupSyntax.use_at.
Print Assumptions ArithmeticInvariantLookupSyntax.prior_value.

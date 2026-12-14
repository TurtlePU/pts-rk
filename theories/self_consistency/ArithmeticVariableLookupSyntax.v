(** Bounded lookup induction for actual consecutive-variable lists. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticArgumentPruning ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticVariableLookupSyntax.
Import ListNotations StructuralCodes ArithmeticArgumentPruning.ArithmeticArgumentPruning ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition capacity B W L:=Add (Add W L) B.
Definition worker_bound G B W L : derives G (Le W (capacity B W L)).
Proof. eapply transitive;[apply extend_right|apply extend_right]. Defined.
Definition list_bound G B W L : derives G (Le L (capacity B W L)).
Proof. eapply transitive;[eapply right_equality;[apply commutative|apply extend_right]|apply extend_right]. Defined.
Definition syntax_bound G B W L : derives G (Le B (capacity B W L)).
Proof. eapply right_equality;[apply commutative|apply extend_right]. Defined.
Definition point R d A l T h E i j a u:=Imp (fact A l Context [i;E])
  (Imp (fact T h Positive [E;j;u]) (Imp (fact R d Natural [a;Add i j]) (Eq u (unary TVar a)))).
Definition at_code B W L R A T E:=alls 4 (capacity B W L)
  (point (up 4 R) (Succ (up 4 B)) (up 4 A) (Succ (up 4 L)) (up 4 T) (Succ (up 4 W)) (up 4 E) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property B W L R A T:=at_code (shift_term B) (shift_term W) (shift_term L) (shift_term R) (shift_term A) (shift_term T) (Var 0).
Lemma point_bounded R d A l T h E i j a u : bounded (point R d A l T h E i j a u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]]. Qed.
Lemma at_bounded B W L R A T E : bounded (at_code B W L R A T E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename R d A l T h E i j a u f : rename_formula f (point R d A l T h E i j a u)=
  point (rename_term f R) (rename_term f d) (rename_term f A) (rename_term f l) (rename_term f T) (rename_term f h) (rename_term f E) (rename_term f i) (rename_term f j) (rename_term f a) (rename_term f u).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename,unary_rename;reflexivity. Qed.
Lemma at_rename B W L R A T E f : rename_formula f (at_code B W L R A T E)=
  at_code (rename_term f B) (rename_term f W) (rename_term f L) (rename_term f R) (rename_term f A) (rename_term f T) (rename_term f E).
Proof. unfold at_code,capacity;rewrite all_block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst R d A l T h E i j a u s : subst_formula s (point R d A l T h E i j a u)=
  point (subst_term s R) (subst_term s d) (subst_term s A) (subst_term s l) (subst_term s T) (subst_term s h) (subst_term s E) (subst_term s i) (subst_term s j) (subst_term s a) (subst_term s u).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma at_subst B W L R A T E s : subst_formula s (at_code B W L R A T E)=
  at_code (subst_term s B) (subst_term s W) (subst_term s L) (subst_term s R) (subst_term s A) (subst_term s T) (subst_term s E).
Proof. unfold at_code,capacity;rewrite ArithmeticUniversalBlocks.block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B W L R A T E : inst E (property B W L R A T)=at_code B W L R A T E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B W L R A T f : rename_formula (lift_rename f) (property B W L R A T)=
  property (rename_term f B) (rename_term f W) (rename_term f L) (rename_term f R) (rename_term f A) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B W L R A T : past (property B W L R A T)=
  before (property (shift_term B) (shift_term W) (shift_term L) (shift_term R) (shift_term A) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B W L R A T E i j a u (HU:derives G (at_code B W L R A T E))
  (HS:derives G (fact A (Succ L) Context [i;E]))
  (HL:derives G (fact T (Succ W) Positive [E;j;u]))
  (HN:derives G (fact R (Succ B) Natural [a;Add i j])) : derives G (Eq u (unary TVar a)).
Proof.
  pose (s:=fun z=>match z with 0=>u|1=>a|2=>j|_=>i end).
  assert (HB:forall z,z<4->derives G (Le (s z) (capacity B W L))).
  { intros [|[|[|[|z]]]] Hz;try lia;unfold s.
    - eapply transitive;[exact (reflects G _ _ (field_bound G T (Succ W) Positive [E;j;u] 2 HL))|apply worker_bound].
    - eapply transitive;[exact (reflects G _ _ (field_bound G R (Succ B) Natural [a;Add i j] 0 HN))|apply syntax_bound].
    - eapply transitive;[exact (reflects G _ _ (field_bound G T (Succ W) Positive [E;j;u] 1 HL))|apply worker_bound].
    - eapply transitive;[exact (reflects G _ _ (field_bound G A (Succ L) Context [i;E] 0 HS))|apply list_bound]. }
  pose proof (assigned 4 G (capacity B W L) _ s HB HU) as H.
  rewrite point_subst in H;cbn [subst_term] in H;rewrite !assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HS) HL) HN).
Defined.
Definition prior_value G B W L R A T E a (HP:derives G (before (property B W L R A T) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code B W L R A T a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticVariableLookupSyntax.
Print Assumptions ArithmeticVariableLookupSyntax.use_at.
Print Assumptions ArithmeticVariableLookupSyntax.prior_value.

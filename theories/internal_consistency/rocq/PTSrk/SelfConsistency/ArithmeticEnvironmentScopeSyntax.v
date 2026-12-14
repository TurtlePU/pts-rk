(** Bounded environment scoping/lookup invariant, retaining original Scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticEnvironmentScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition result R d n k i u:=And (Le (Succ i) k) (fact R d Scope [n;u]).
Definition point R d T h n k E i u:=Imp (fact T h (slot EnvScope) [n;k;E])
  (Imp (fact T h (slot EnvGet) [E;i;u]) (result R d n k i u)).
Definition at_code W R d T E:=alls 4 W
  (point (up 4 R) (up 4 d) (up 4 T) (Succ (up 4 W)) (Var 3) (Var 2) (up 4 E) (Var 1) (Var 0)).
Definition property W R d T:=at_code (shift_term W) (shift_term R) (shift_term d) (shift_term T) (Var 0).
Lemma result_bounded R d n k i u : bounded (result R d n k i u).
Proof. apply bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma point_bounded R d T h n k E i u : bounded (point R d T h n k E i u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply result_bounded]]. Qed.
Lemma at_bounded W R d T E : bounded (at_code W R d T E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma result_rename R d n k i u f : rename_formula f (result R d n k i u)=
  result (rename_term f R) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f i) (rename_term f u).
Proof. unfold result;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_rename R d T h n k E i u f : rename_formula f (point R d T h n k E i u)=
  point (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f h) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f i) (rename_term f u).
Proof. unfold point,result;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma result_subst R d n k i u s : subst_formula s (result R d n k i u)=
  result (subst_term s R) (subst_term s d) (subst_term s n) (subst_term s k) (subst_term s i) (subst_term s u).
Proof. unfold result;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma point_subst R d T h n k E i u s : subst_formula s (point R d T h n k E i u)=
  point (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s h) (subst_term s n) (subst_term s k) (subst_term s E) (subst_term s i) (subst_term s u).
Proof. unfold point,result;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W R d T E f : rename_formula f (at_code W R d T E)=
  at_code (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W R d T E s : subst_formula s (at_code W R d T E)=
  at_code (subst_term s W) (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W R d T E : inst E (property W R d T)=at_code W R d T E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W R d T f : rename_formula (lift_rename f) (property W R d T)=
  property (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W R d T : past (property W R d T)=
  before (property (shift_term W) (shift_term R) (shift_term d) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W R d T E n k i u (HU:derives G (at_code W R d T E))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [n;k;E]))
  (HL:derives G (fact T (Succ W) (slot EnvGet) [E;i;u])) : derives G (result R d n k i u).
Proof.
  pose (s:=fun z=>match z with 0=>u|1=>i|2=>k|_=>n end).
  assert (HB:forall z,z<4->derives G (Le (s z) W)).
  { intros [|[|[|[|z]]]] Hz;try lia;unfold s.
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvGet) [E;i;u] 2 HL)).
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvGet) [E;i;u] 1 HL)).
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvScope) [n;k;E] 1 HS)).
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvScope) [n;k;E] 0 HS)). }
  pose proof (assigned 4 G W _ s HB HU) as H.
  rewrite point_subst in H;cbn [subst_term] in H;rewrite !assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HS) HL).
Defined.
Definition prior_value G W R d T E a (HP:derives G (before (property W R d T) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W R d T a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticEnvironmentScopeSyntax.
Print Assumptions ArithmeticEnvironmentScopeSyntax.use_at.
Print Assumptions ArithmeticEnvironmentScopeSyntax.prior_value.

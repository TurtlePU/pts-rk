(** The bounded induction conclusion constructs a fourth Shift edge. Its
    new root bound is explicit; child bounds will descend from that root. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticShiftCompletionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point W T n j k t a b u:=Imp (Le k j)
  (Imp (fact T n Shift [j;t;a]) (Imp (fact T n Shift [k;a;u]) (Imp (fact T n Shift [k;t;b])
    (Imp (Le (invoke Shift [Succ j;b;u]) W) (fact T n Shift [Succ j;b;u]))))).
Definition at_code W T n t:=alls 5 W
  (point (up 5 W) (up 5 T) (up 5 n) (Var 4) (Var 3) (up 5 t) (Var 2) (Var 1) (Var 0)).
Definition property W T n:=at_code (shift_term W) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded W T n j k t a b u : bounded (point W T n j k t a b u).
Proof. unfold point;repeat first [apply bounded_imp|apply fact_bounded|constructor]. Qed.
Lemma at_bounded W T n t : bounded (at_code W T n t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T n j k t a b u f : rename_formula f (point W T n j k t a b u)=
  point (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f k)
    (rename_term f t) (rename_term f a) (rename_term f b) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst W T n j k t a b u s : subst_formula s (point W T n j k t a b u)=
  point (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s j) (subst_term s k)
    (subst_term s t) (subst_term s a) (subst_term s b) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename W T n t f : rename_formula f (at_code W T n t)=
  at_code (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T n t s : subst_formula s (at_code W T n t)=
  at_code (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T n t : inst t (property W T n)=at_code W T n t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T n f : rename_formula (lift_rename f) (property W T n)=
  property (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T n : past (property W T n)=
  before (property (shift_term W) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T t j k a b u (HP:derives G (at_code W T (Succ W) t))
  (HK:derives G (Le k j)) (H1:derives G (fact T (Succ W) Shift [j;t;a]))
  (H2:derives G (fact T (Succ W) Shift [k;a;u])) (H3:derives G (fact T (Succ W) Shift [k;t;b]))
  (HB:derives G (Le (invoke Shift [Succ j;b;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;b;u]).
Proof.
  pose (s:=fun z=>match z with 0=>u|1=>b|2=>a|3=>k|_=>j end).
  assert (HS:forall z,z<5->derives G (Le (s z) W)).
  { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold s;apply reflects;
      first [exact (field_bound G T (Succ W) Shift [k;a;u] 2 H2)|
        exact (field_bound G T (Succ W) Shift [k;t;b] 2 H3)|
        exact (field_bound G T (Succ W) Shift [j;t;a] 2 H1)|
        exact (field_bound G T (Succ W) Shift [k;t;b] 0 H3)|
        exact (field_bound G T (Succ W) Shift [j;t;a] 0 H1)]. }
  pose proof (assigned 5 G W _ s HS HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) H1) H2) H3) HB).
Defined.
Definition prior_value G W T n t a (HP:derives G (before (property W T n) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code W T n a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticShiftCompletionSyntax.
Print Assumptions ArithmeticShiftCompletionSyntax.use_at.

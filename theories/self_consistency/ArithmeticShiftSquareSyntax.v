(** Bounded source-code induction for ordered insertion squares. All six
    changing parameters are bounded by actual original Shift facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticShiftSquareSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point T n j k x a b u v:=Imp (Le k j)
  (Imp (fact T n Shift [j;x;a]) (Imp (fact T n Shift [k;a;u])
    (Imp (fact T n Shift [k;x;b]) (Imp (fact T n Shift [Succ j;b;v]) (Eq u v))))).
Definition at_code W T n x:=alls 6 W
  (point (up 6 T) (up 6 n) (Var 5) (Var 4) (up 6 x) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T n:=at_code (shift_term W) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded T n j k x a b u v : bounded (point T n j k x a b u v).
Proof. unfold point;repeat first [apply bounded_imp|apply fact_bounded|constructor]. Qed.
Lemma at_bounded W T n x : bounded (at_code W T n x).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename T n j k x a b u v f : rename_formula f (point T n j k x a b u v)=
  point (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f k) (rename_term f x)
    (rename_term f a) (rename_term f b) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst T n j k x a b u v s : subst_formula s (point T n j k x a b u v)=
  point (subst_term s T) (subst_term s n) (subst_term s j) (subst_term s k) (subst_term s x)
    (subst_term s a) (subst_term s b) (subst_term s u) (subst_term s v).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W T n x f : rename_formula f (at_code W T n x)=
  at_code (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f x).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T n x s : subst_formula s (at_code W T n x)=
  at_code (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s x).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T n x : inst x (property W T n)=at_code W T n x.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T n f : rename_formula (lift_rename f) (property W T n)=
  property (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T n : past (property W T n)=
  before (property (shift_term W) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T x j k a b u v (HP:derives G (at_code W T (Succ W) x))
  (HK:derives G (Le k j)) (H1:derives G (fact T (Succ W) Shift [j;x;a]))
  (H2:derives G (fact T (Succ W) Shift [k;a;u])) (H3:derives G (fact T (Succ W) Shift [k;x;b]))
  (H4:derives G (fact T (Succ W) Shift [Succ j;b;v])) : derives G (Eq u v).
Proof.
  pose (s:=fun z=>match z with 0=>v|1=>u|2=>b|3=>a|4=>k|_=>j end).
  assert (HB:forall z,z<6->derives G (Le (s z) W)).
  { intros [|[|[|[|[|[|z]]]]]] Hz;try lia;unfold s;apply reflects;
      first [exact (field_bound G T (Succ W) Shift [Succ j;b;v] 2 H4)|
        exact (field_bound G T (Succ W) Shift [k;a;u] 2 H2)|
        exact (field_bound G T (Succ W) Shift [k;x;b] 2 H3)|
        exact (field_bound G T (Succ W) Shift [j;x;a] 2 H1)|
        exact (field_bound G T (Succ W) Shift [k;x;b] 0 H3)|
        exact (field_bound G T (Succ W) Shift [j;x;a] 0 H1)]. }
  pose proof (assigned 6 G W _ s HB HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) H1) H2) H3) H4).
Defined.
Definition prior_value G W T n x a (HP:derives G (before (property W T n) x))
  (HA:derives G (Le (Succ a) x)) : derives G (at_code W T n a).
Proof. pose proof (use_row G _ x a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticShiftSquareSyntax.
Print Assumptions ArithmeticShiftSquareSyntax.use_at.

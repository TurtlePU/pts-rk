(** Source-code induction for original annotated Shift/Substitute interchange.
    Original facts stay in the smaller model; only the derived replacement
    shift inhabits the one fixed larger model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticInterchangeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point S n T m j k u v t s x h y:=Imp (Le j k)
  (Imp (fact S n Substitute [j;u;t;s]) (Imp (fact S n Shift [k;s;x])
    (Imp (fact T m Shift [k;u;v]) (Imp (fact S n Shift [Succ k;t;h])
      (Imp (fact S n Substitute [j;v;h;y]) (Eq x y)))))).
Definition at_code B S n T m t:=alls 8 B
  (point (up 8 S) (up 8 n) (up 8 T) (up 8 m) (Var 7) (Var 6) (Var 5) (Var 4)
    (up 8 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property B S n T m:=at_code (shift_term B) (shift_term S) (shift_term n) (shift_term T) (shift_term m) (Var 0).
Lemma point_bounded S n T m j k u v t s x h y : bounded (point S n T m j k u v t s x h y).
Proof. unfold point;repeat first [apply bounded_imp|apply fact_bounded|constructor]. Qed.
Lemma at_bounded B S n T m t : bounded (at_code B S n T m t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename S n T m j k u v t s x h y f : rename_formula f (point S n T m j k u v t s x h y)=point (rename_term f S) (rename_term f n) (rename_term f T) (rename_term f m) (rename_term f j) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f t) (rename_term f s) (rename_term f x) (rename_term f h) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst S n T m j k u v t s x h y f : subst_formula f (point S n T m j k u v t s x h y)=point (subst_term f S) (subst_term f n) (subst_term f T) (subst_term f m) (subst_term f j) (subst_term f k) (subst_term f u) (subst_term f v) (subst_term f t) (subst_term f s) (subst_term f x) (subst_term f h) (subst_term f y).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename B S n T m t f : rename_formula f (at_code B S n T m t)=at_code (rename_term f B) (rename_term f S) (rename_term f n) (rename_term f T) (rename_term f m) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst B S n T m t f : subst_formula f (at_code B S n T m t)=at_code (subst_term f B) (subst_term f S) (subst_term f n) (subst_term f T) (subst_term f m) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B S n T m t : inst t (property B S n T m)=at_code B S n T m t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B S n T m f : rename_formula (lift_rename f) (property B S n T m)=property (rename_term f B) (rename_term f S) (rename_term f n) (rename_term f T) (rename_term f m).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B S n T m : past (property B S n T m)=before (property (shift_term B) (shift_term S) (shift_term n) (shift_term T) (shift_term m)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B S W T t j k u v s x h y (HP:derives G (at_code B S (Succ B) T (Succ W) t))
  (HK:derives G (Le j k)) (HS:derives G (fact S (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HH:derives G (fact S (Succ B) Shift [Succ k;t;h]))
  (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose (f:=fun z=>match z with 0=>y|1=>h|2=>x|3=>s|4=>v|5=>u|6=>k|_=>j end).
  assert (HB:forall z,z<8->derives G (Le (f z) B)).
  { intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try lia;unfold f;apply reflects;
      first [exact (field_bound G S (Succ B) Substitute [j;v;h;y] 3 HY)|
        exact (field_bound G S (Succ B) Substitute [j;v;h;y] 2 HY)|
        exact (field_bound G S (Succ B) Shift [k;s;x] 2 HX)|
        exact (field_bound G S (Succ B) Substitute [j;u;t;s] 3 HS)|
        exact (field_bound G S (Succ B) Substitute [j;v;h;y] 1 HY)|
        exact (field_bound G S (Succ B) Substitute [j;u;t;s] 1 HS)|
        exact (field_bound G S (Succ B) Shift [k;s;x] 0 HX)|
        exact (field_bound G S (Succ B) Substitute [j;u;t;s] 0 HS)]. }
  pose proof (assigned 8 G B _ f HB HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _
    (imp_elim _ _ _ H HK) HS) HX) HV) HH) HY).
Defined.
Definition prior_value G B S n T m t a (HP:derives G (before (property B S n T m) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code B S n T m a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticInterchangeSyntax.
Print Assumptions ArithmeticInterchangeSyntax.use_at.

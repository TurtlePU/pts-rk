(** Bounded source induction for constructing original Shift witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticShiftOutputSyntax.
Module ArithmeticShiftTotalitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticShiftOutputSyntax.ArithmeticShiftOutputSyntax.
Definition point B S W T n k t:=Imp (Le k n) (Imp (fact S (Succ B) Scope [n;t]) (certificate W T n k t)).
Definition at_code B S W T t:=alls 2 B (point (up 2 B) (up 2 S) (up 2 W) (up 2 T) (Var 1) (Var 0) (up 2 t)).
Definition property B S W T:=at_code (shift_term B) (shift_term S) (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded B S W T n k t : bounded (point B S W T n k t).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply certificate_bounded]]. Qed.
Lemma at_bounded B S W T t : bounded (at_code B S W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B S W T n k t f : rename_formula f (point B S W T n k t)=
  point (rename_term f B) (rename_term f S) (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f t).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst B S W T n k t f : subst_formula f (point B S W T n k t)=
  point (subst_term f B) (subst_term f S) (subst_term f W) (subst_term f T) (subst_term f n) (subst_term f k) (subst_term f t).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,certificate_subst;reflexivity. Qed.
Lemma at_rename B S W T t f : rename_formula f (at_code B S W T t)=
  at_code (rename_term f B) (rename_term f S) (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst B S W T t f : subst_formula f (at_code B S W T t)=
  at_code (subst_term f B) (subst_term f S) (subst_term f W) (subst_term f T) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B S W T t : inst t (property B S W T)=at_code B S W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B S W T f : rename_formula (lift_rename f) (property B S W T)=
  property (rename_term f B) (rename_term f S) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B S W T : past (property B S W T)=
  before (property (shift_term B) (shift_term S) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B S W T n k t (HP:derives G (at_code B S W T t))
  (HK:derives G (Le k n)) (HF:derives G (fact S (Succ B) Scope [n;t])) : derives G (certificate W T n k t).
Proof.
  pose (f:=fun z=>match z with 0=>k|_=>n end).
  assert (HN:derives G (Le n B)) by (apply reflects;exact (field_bound G S (Succ B) Scope [n;t] 0 HF)).
  assert (HB:forall z,z<2->derives G (Le (f z) B)).
  { intros [|[|z]] Hz;try lia;unfold f;[eapply transitive;[exact HK|exact HN]|exact HN]. }
  pose proof (assigned 2 G B _ f HB HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HK) HF).
Defined.
Definition prior_value G B S W T t a (HP:derives G (before (property B S W T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code B S W T a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticShiftTotalitySyntax.
Print Assumptions ArithmeticShiftTotalitySyntax.use_at.

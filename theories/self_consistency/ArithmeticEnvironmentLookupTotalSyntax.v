(** Actual bounded lookup existence for every in-range index of a scoped list. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticEnvironmentLookupTotalSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition certificate W Y U E i:=BEx W
  (fact (shift_term U) (Succ (shift_term Y)) (slot EnvGet) [shift_term E;shift_term i;Var 0]).
Definition point W T Y U E n k i:=Imp (fact T (Succ W) (slot EnvScope) [n;k;E])
  (Imp (Le (Succ i) k) (certificate W Y U E i)).
Definition at_code W T Y U E:=alls 3 W
  (point (up 3 W) (up 3 T) (up 3 Y) (up 3 U) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property W T Y U:=at_code (shift_term W) (shift_term T) (shift_term Y) (shift_term U) (Var 0).
Lemma certificate_bounded W Y U E i : bounded (certificate W Y U E i).
Proof. apply bounded_ex,fact_bounded. Qed.
Lemma certificate_rename W Y U E i f : rename_formula f (certificate W Y U E i)=
  certificate (rename_term f W) (rename_term f Y) (rename_term f U) (rename_term f E) (rename_term f i).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst W Y U E i s : subst_formula s (certificate W Y U E i)=
  certificate (subst_term s W) (subst_term s Y) (subst_term s U) (subst_term s E) (subst_term s i).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W Y U E i v (BV:derives G (Le v W))
  (HG:derives G (fact U (Succ Y) (slot EnvGet) [E;i;v])) : derives G (certificate W Y U E i).
Proof.
  apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero].
  rewrite fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;assumption.
Defined.
Lemma point_bounded W T Y U E n k i : bounded (point W T Y U E n k i).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply certificate_bounded]]. Qed.
Lemma point_rename W T Y U E n k i f : rename_formula f (point W T Y U E n k i)=
  point (rename_term f W) (rename_term f T) (rename_term f Y) (rename_term f U) (rename_term f E) (rename_term f n) (rename_term f k) (rename_term f i).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst W T Y U E n k i s : subst_formula s (point W T Y U E n k i)=
  point (subst_term s W) (subst_term s T) (subst_term s Y) (subst_term s U) (subst_term s E) (subst_term s n) (subst_term s k) (subst_term s i).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded W T Y U E : bounded (at_code W T Y U E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W T Y U E f : rename_formula f (at_code W T Y U E)=
  at_code (rename_term f W) (rename_term f T) (rename_term f Y) (rename_term f U) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T Y U E s : subst_formula s (at_code W T Y U E)=
  at_code (subst_term s W) (subst_term s T) (subst_term s Y) (subst_term s U) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T Y U E : inst E (property W T Y U)=at_code W T Y U E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T Y U f : rename_formula (lift_rename f) (property W T Y U)=
  property (rename_term f W) (rename_term f T) (rename_term f Y) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T Y U : past (property W T Y U)=
  before (property (shift_term W) (shift_term T) (shift_term Y) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T Y U E n k i (HU:derives G (at_code W T Y U E))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [n;k;E]))
  (HI:derives G (Le (Succ i) k)) : derives G (certificate W Y U E i).
Proof.
  pose (s:=fun z=>match z with 0=>i|1=>k|_=>n end).
  assert (BK:derives G (Le k W)) by
    (apply reflects;exact (field_bound G T (Succ W) (slot EnvScope) [n;k;E] 1 HS)).
  assert (HB:forall z,z<3->derives G (Le (s z) W)).
  { intros [|[|[|z]]] Hz;try lia;unfold s.
    - eapply transitive;[apply successor_right,reflexive|eapply transitive;[exact HI|exact BK]].
    - exact BK.
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvScope) [n;k;E] 0 HS)). }
  pose proof (assigned 3 G W _ s HB HU) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HS) HI).
Defined.
Definition prior_value G W T Y U E a (HP:derives G (before (property W T Y U) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W T Y U a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition environment_equal G W Y U E i q (HE:derives G (Eq E q))
  (H:derives G (certificate W Y U E i)) : derives G (certificate W Y U q i).
Proof.
  pose proof (eq_subst G E q (certificate (shift_term W) (shift_term Y) (shift_term U) (Var 0) (shift_term i))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
Definition index_equal G W Y U E i q (HE:derives G (Eq i q))
  (H:derives G (certificate W Y U E i)) : derives G (certificate W Y U E q).
Proof.
  pose proof (eq_subst G i q (certificate (shift_term W) (shift_term Y) (shift_term U) (shift_term E) (Var 0))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
End ArithmeticEnvironmentLookupTotalSyntax.
Print Assumptions ArithmeticEnvironmentLookupTotalSyntax.introduce.
Print Assumptions ArithmeticEnvironmentLookupTotalSyntax.use_at.

(** A bounded witness for lookup after shifting a finite environment.
    The value remains bounded by the source environment carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticEnvironmentLookupShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition certificate W R d Y U F i u:=BEx W
  (And (fact (shift_term U) (Succ (shift_term Y)) (slot EnvGet) [shift_term F;shift_term i;Var 0])
    (fact (shift_term R) (shift_term d) Shift [Zero;shift_term u;Var 0])).
Definition point W R d T Y U E F i u:=Imp (fact T (Succ W) (slot EnvShift) [E;F])
  (Imp (fact T (Succ W) (slot EnvGet) [E;i;u]) (certificate W R d Y U F i u)).
Definition at_code W R d T Y U E:=alls 3 W
  (point (up 3 W) (up 3 R) (up 3 d) (up 3 T) (up 3 Y) (up 3 U) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property W R d T Y U:=at_code (shift_term W) (shift_term R) (shift_term d)
  (shift_term T) (shift_term Y) (shift_term U) (Var 0).
Lemma certificate_bounded W R d Y U F i u : bounded (certificate W R d Y U F i u).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename W R d Y U F i u f : rename_formula f (certificate W R d Y U F i u)=
  certificate (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f Y) (rename_term f U) (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst W R d Y U F i u s : subst_formula s (certificate W R d Y U F i u)=
  certificate (subst_term s W) (subst_term s R) (subst_term s d) (subst_term s Y) (subst_term s U) (subst_term s F) (subst_term s i) (subst_term s u).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W R d Y U F i u v (BV:derives G (Le v W))
  (HG:derives G (fact U (Succ Y) (slot EnvGet) [F;i;v]))
  (HS:derives G (fact R d Shift [Zero;u;v])) : derives G (certificate W R d Y U F i u).
Proof.
  apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero].
  rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[exact BV|apply and_intro;assumption].
Defined.
Lemma point_bounded W R d T Y U E F i u : bounded (point W R d T Y U E F i u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply certificate_bounded]]. Qed.
Lemma point_rename W R d T Y U E F i u f : rename_formula f (point W R d T Y U E F i u)=
  point (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f Y) (rename_term f U) (rename_term f E) (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst W R d T Y U E F i u s : subst_formula s (point W R d T Y U E F i u)=
  point (subst_term s W) (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s Y) (subst_term s U) (subst_term s E) (subst_term s F) (subst_term s i) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded W R d T Y U E : bounded (at_code W R d T Y U E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W R d T Y U E f : rename_formula f (at_code W R d T Y U E)=
  at_code (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f Y) (rename_term f U) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W R d T Y U E s : subst_formula s (at_code W R d T Y U E)=
  at_code (subst_term s W) (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s Y) (subst_term s U) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W R d T Y U E : inst E (property W R d T Y U)=at_code W R d T Y U E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W R d T Y U f : rename_formula (lift_rename f) (property W R d T Y U)=
  property (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f Y) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W R d T Y U : past (property W R d T Y U)=
  before (property (shift_term W) (shift_term R) (shift_term d) (shift_term T) (shift_term Y) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W R d T Y U E F i u (HU:derives G (at_code W R d T Y U E))
  (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F]))
  (HG:derives G (fact T (Succ W) (slot EnvGet) [E;i;u])) : derives G (certificate W R d Y U F i u).
Proof.
  pose (s:=fun z=>match z with 0=>u|1=>i|_=>F end).
  assert (HB:forall z,z<3->derives G (Le (s z) W)).
  { intros [|[|[|z]]] Hz;try lia;unfold s.
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvGet) [E;i;u] 2 HG)).
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvGet) [E;i;u] 1 HG)).
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvShift) [E;F] 1 HS)). }
  pose proof (assigned 3 G W _ s HB HU) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HS) HG).
Defined.
Definition prior_value G W R d T Y U E a (HP:derives G (before (property W R d T Y U) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W R d T Y U a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition environment_equal G W R d Y U F i u q (HE:derives G (Eq F q))
  (H:derives G (certificate W R d Y U F i u)) : derives G (certificate W R d Y U q i u).
Proof.
  pose proof (eq_subst G F q (certificate (shift_term W) (shift_term R) (shift_term d) (shift_term Y) (shift_term U) (Var 0) (shift_term i) (shift_term u))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
Definition index_equal G W R d Y U F i u q (HE:derives G (Eq i q))
  (H:derives G (certificate W R d Y U F i u)) : derives G (certificate W R d Y U F q u).
Proof.
  pose proof (eq_subst G i q (certificate (shift_term W) (shift_term R) (shift_term d) (shift_term Y) (shift_term U) (shift_term F) (Var 0) (shift_term u))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
Definition input_equal G W R d Y U F i u q (HE:derives G (Eq u q))
  (H:derives G (certificate W R d Y U F i u)) : derives G (certificate W R d Y U F i q).
Proof.
  pose proof (eq_subst G u q (certificate (shift_term W) (shift_term R) (shift_term d) (shift_term Y) (shift_term U) (shift_term F) (shift_term i) (Var 0))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
End ArithmeticEnvironmentLookupShiftSyntax.
Print Assumptions ArithmeticEnvironmentLookupShiftSyntax.introduce.
Print Assumptions ArithmeticEnvironmentLookupShiftSyntax.use_at.

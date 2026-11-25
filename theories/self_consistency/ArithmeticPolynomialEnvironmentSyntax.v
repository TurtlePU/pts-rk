(** Bounded environment shift output with actual graph and scope facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticPairSquaring.
Module ArithmeticPolynomialEnvironmentSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition certificate Z U n k E:=BEx (ArithmeticPairSquaring.square E)
 (And (fact (shift_term U) (Succ (shift_term Z)) (slot EnvShift) [shift_term E;Var 0])
 (fact (shift_term U) (Succ (shift_term Z)) (slot EnvScope) [Succ (shift_term n);shift_term k;Var 0])).
Lemma certificate_bounded Z U n k E : bounded (certificate Z U n k E).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename Z U n k E f : rename_formula f (certificate Z U n k E)=
 certificate (rename_term f Z) (rename_term f U) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold certificate,BEx,ArithmeticPairSquaring.square;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst Z U n k E s : subst_formula s (certificate Z U n k E)=
 certificate (subst_term s Z) (subst_term s U) (subst_term s n) (subst_term s k) (subst_term s E).
Proof. unfold certificate,BEx,ArithmeticPairSquaring.square;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
 cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G Z U n k E F (HE:derives G (Le F (ArithmeticPairSquaring.square E)))
 (HS:derives G (fact U (Succ Z) (slot EnvShift) [E;F]))
 (HC:derives G (fact U (Succ Z) (slot EnvScope) [Succ n;k;F])) : derives G (certificate Z U n k E).
Proof. apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero];rewrite !fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HE|apply and_intro;assumption]. Defined.
Definition point W T Z U n k E:=Imp (fact T (Succ W) (slot EnvScope) [n;k;E]) (certificate Z U n k E).
Definition at_code W T Z U E:=alls 2 W
  (point (up 2 W) (up 2 T) (up 2 Z) (up 2 U) (Var 1) (Var 0) (up 2 E)).
Definition property W T Z U:=at_code (shift_term W) (shift_term T) (shift_term Z) (shift_term U) (Var 0).
Lemma point_bounded W T Z U n k E : bounded (point W T Z U n k E).
Proof. apply bounded_imp;[apply fact_bounded|apply certificate_bounded]. Qed.
Lemma point_rename W T Z U n k E f : rename_formula f (point W T Z U n k E)=
  point (rename_term f W) (rename_term f T) (rename_term f Z) (rename_term f U) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst W T Z U n k E s : subst_formula s (point W T Z U n k E)=
  point (subst_term s W) (subst_term s T) (subst_term s Z) (subst_term s U) (subst_term s n) (subst_term s k) (subst_term s E).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded W T Z U E : bounded (at_code W T Z U E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W T Z U E f : rename_formula f (at_code W T Z U E)=
  at_code (rename_term f W) (rename_term f T) (rename_term f Z) (rename_term f U) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T Z U E s : subst_formula s (at_code W T Z U E)=
  at_code (subst_term s W) (subst_term s T) (subst_term s Z) (subst_term s U) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T Z U E : inst E (property W T Z U)=at_code W T Z U E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T Z U f : rename_formula (lift_rename f) (property W T Z U)=
  property (rename_term f W) (rename_term f T) (rename_term f Z) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T Z U : past (property W T Z U)=
  before (property (shift_term W) (shift_term T) (shift_term Z) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T Z U E n k (HU:derives G (at_code W T Z U E))
  (HF:derives G (fact T (Succ W) (slot EnvScope) [n;k;E])) : derives G (certificate Z U n k E).
Proof.
  pose (s:=fun z=>match z with 0=>k|_=>n end).
  assert (HB:forall z,z<2->derives G (Le (s z) W)).
  { intros [|[|z]] Hz;try lia;unfold s.
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvScope) [n;k;E] 1 HF)).
    - exact (reflects G _ _ (field_bound G T (Succ W) (slot EnvScope) [n;k;E] 0 HF)). }
  pose proof (assigned 2 G W _ s HB HU) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_value G W T Z U E a (HP:derives G (before (property W T Z U) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W T Z U a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition length_equal G Z U n k E q (HE:derives G (Eq n q))
  (H:derives G (certificate Z U n k E)) : derives G (certificate Z U q k E).
Proof.
  pose proof (eq_subst G n q (certificate (shift_term Z) (shift_term U) (Var 0) (shift_term k) (shift_term E))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
Definition arity_equal G Z U n k E q (HE:derives G (Eq k q))
  (H:derives G (certificate Z U n k E)) : derives G (certificate Z U n q E).
Proof.
  pose proof (eq_subst G k q (certificate (shift_term Z) (shift_term U) (shift_term n) (Var 0) (shift_term E))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
Definition input_equal G Z U n k E q (HE:derives G (Eq E q))
  (H:derives G (certificate Z U n k E)) : derives G (certificate Z U n k q).
Proof.
  pose proof (eq_subst G E q (certificate (shift_term Z) (shift_term U) (shift_term n) (shift_term k) (Var 0))) as D.
  unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D HE H).
Defined.
End ArithmeticPolynomialEnvironmentSyntax.
Print Assumptions ArithmeticPolynomialEnvironmentSyntax.introduce.
Print Assumptions ArithmeticPolynomialEnvironmentSyntax.use_at.

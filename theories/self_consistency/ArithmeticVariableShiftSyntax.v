(** Bounded shift construction for consecutive variables, remembering the
    elementary bounds of both the actual source and the constructed target. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticVariableEnvironmentProgram
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticVariableListBounds ArithmeticVariableListSyntax.
Module ArithmeticVariableShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticVariableListBounds.ArithmeticVariableListBounds.
Definition result N W T A i k E F:=And (envelope (exponent N k) E)
  (And (ArithmeticVariableListSyntax.entry N W T A (Succ i) k F) (fact T (Succ W) (slot EnvShift) [E;F])).
Definition certificate N W T A i k E:=BEx (Exp (exponent N k))
  (result (shift_term N) (shift_term W) (shift_term T) (shift_term A) (shift_term i) (shift_term k) (shift_term E) (Var 0)).
Definition point N W T A i k E:=Imp (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i E)
  (Imp (fact T (Succ W) (slot EnvScope) [N;k;E]) (Imp (Le (Add (Succ i) k) N) (certificate N W T A i k E))).
Definition at_code N W T A k:=alls 2 W
  (point (up 2 N) (up 2 W) (up 2 T) (up 2 A) (Var 1) (up 2 k) (Var 0)).
Definition property N W T A:=at_code (shift_term N) (shift_term W) (shift_term T) (shift_term A) (Var 0).
Lemma result_bounded N W T A i k E F : bounded (result N W T A i k E F).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticVariableListSyntax.entry_bounded|apply fact_bounded]]. Qed.
Lemma result_rename N W T A i k E F f : rename_formula f (result N W T A i k E F)=
  result (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f i) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold result;cbn [rename_formula];rewrite envelope_rename,exponent_rename,ArithmeticVariableListSyntax.entry_rename,fact_rename;reflexivity. Qed.
Lemma result_subst N W T A i k E F s : subst_formula s (result N W T A i k E F)=
  result (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s i) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. unfold result;cbn [subst_formula];rewrite ArithmeticNaturalTotality.envelope_subst,exponent_subst,ArithmeticVariableListSyntax.entry_subst,fact_subst;reflexivity. Qed.
Lemma certificate_bounded N W T A i k E : bounded (certificate N W T A i k E).
Proof. apply bounded_ex,result_bounded. Qed.
Lemma certificate_rename N W T A i k E f : rename_formula f (certificate N W T A i k E)=
  certificate (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f i) (rename_term f k) (rename_term f E).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite result_rename,?exponent_rename,!rename_shift;reflexivity. Qed.
Lemma certificate_subst N W T A i k E s : subst_formula s (certificate N W T A i k E)=
  certificate (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s i) (subst_term s k) (subst_term s E).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite result_subst,?exponent_subst,!lift_shift;reflexivity. Qed.
Definition introduce G N W T A i k E F (HR:derives G (result N W T A i k E F)) : derives G (certificate N W T A i k E).
Proof.
  apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero];rewrite result_subst,?exponent_subst;
    cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.extend_right|eapply and_left;eapply and_left;eapply and_right;exact HR]|exact HR].
Defined.
Lemma point_bounded N W T A i k E : bounded (point N W T A i k E).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply certificate_bounded]]]. Qed.
Lemma point_rename N W T A i k E f : rename_formula f (point N W T A i k E)=
  point (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f i) (rename_term f k) (rename_term f E).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticVariableEnvironmentProgram.fact_rename,fact_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst N W T A i k E s : subst_formula s (point N W T A i k E)=
  point (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s i) (subst_term s k) (subst_term s E).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticVariableEnvironmentProgram.fact_subst,fact_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded N W T A k : bounded (at_code N W T A k).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename N W T A k f : rename_formula f (at_code N W T A k)=
  at_code (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f k).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst N W T A k s : subst_formula s (at_code N W T A k)=
  at_code (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s k).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst N W T A k : inst k (property N W T A)=at_code N W T A k.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename N W T A f : rename_formula (lift_rename f) (property N W T A)=
  property (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property N W T A : past (property N W T A)=
  before (property (shift_term N) (shift_term W) (shift_term T) (shift_term A)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G N W T A i k E (HP:derives G (at_code N W T A k))
  (HV:derives G (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i E))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [N;k;E]))
  (HI:derives G (Le (Add (Succ i) k) N)) : derives G (certificate N W T A i k E).
Proof.
  pose (a:=fun z=>match z with 0=>E|_=>i end).
  assert (HB:forall z,z<2->derives G (Le (a z) W)).
  { intros [|[|z]] Hz;try lia;unfold a;apply reflects;
    [exact (field_bound G T (Succ W) (slot EnvScope) [N;k;E] 2 HS)|exact (field_bound G A (Succ W) Context [i;E] 0 HV)]. }
  pose proof (assigned 2 G W _ a HB HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HV) HS) HI).
Defined.
Definition prior_value G N W T A k j (HP:derives G (before (property N W T A) k))
  (HJ:derives G (Le (Succ j) k)) : derives G (at_code N W T A j).
Proof. pose proof (use_row G _ k j HP HJ) as H;rewrite property_inst in H;exact H. Defined.
Definition length_equal G N W T A i k l E (HE:derives G (Eq k l)) (HP:derives G (certificate N W T A i k E)) : derives G (certificate N W T A i l E).
Proof.
  pose proof (eq_subst G k l (certificate (shift_term N) (shift_term W) (shift_term T) (shift_term A) (shift_term i) (Var 0) (shift_term E))) as H.
  unfold inst in H;rewrite !certificate_subst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition source_equal G N W T A i k E F (HE:derives G (Eq E F)) (HP:derives G (certificate N W T A i k E)) : derives G (certificate N W T A i k F).
Proof.
  pose proof (eq_subst G E F (certificate (shift_term N) (shift_term W) (shift_term T) (shift_term A) (shift_term i) (shift_term k) (Var 0))) as H.
  unfold inst in H;rewrite !certificate_subst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
End ArithmeticVariableShiftSyntax.
Print Assumptions ArithmeticVariableShiftSyntax.certificate_bounded.
Print Assumptions ArithmeticVariableShiftSyntax.use_at.

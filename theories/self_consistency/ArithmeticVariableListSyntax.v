(** A bounded consecutive-variable list with its original EnvScope fact.
    The length and offset are numerical inputs, not source judgments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticHereditaryProgram
  ArithmeticVariableEnvironmentProgram ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticVariableListBounds.
Module ArithmeticVariableListSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticVariableListBounds.ArithmeticVariableListBounds.
Definition entry N W T A i k E:=And (envelope (exponent N k) E)
  (And (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i E)
    (fact T (Succ W) (slot EnvScope) [N;k;E])).
Definition certificate N W T A i k:=BEx (Exp (exponent N k))
  (entry (shift_term N) (shift_term W) (shift_term T) (shift_term A) (shift_term i) (shift_term k) (Var 0)).
Definition point N W T A i k:=Imp (Le (Add i k) N) (certificate N W T A i k).
Definition at_code N W T A k:=BAll N
  (point (shift_term N) (shift_term W) (shift_term T) (shift_term A) (Var 0) (shift_term k)).
Definition property N W T A:=at_code (shift_term N) (shift_term W) (shift_term T) (shift_term A) (Var 0).
Lemma entry_bounded N W T A i k E : bounded (entry N W T A i k E).
Proof. apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma entry_rename N W T A i k E f : rename_formula f (entry N W T A i k E)=
  entry (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f i) (rename_term f k) (rename_term f E).
Proof. unfold entry;cbn [rename_formula];rewrite envelope_rename,exponent_rename,ArithmeticVariableEnvironmentProgram.fact_rename,fact_rename;reflexivity. Qed.
Lemma entry_subst N W T A i k E s : subst_formula s (entry N W T A i k E)=
  entry (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s i) (subst_term s k) (subst_term s E).
Proof. unfold entry;cbn [subst_formula];rewrite ArithmeticNaturalTotality.envelope_subst,exponent_subst,ArithmeticVariableEnvironmentProgram.fact_subst,fact_subst;reflexivity. Qed.
Lemma certificate_bounded N W T A i k : bounded (certificate N W T A i k).
Proof. apply bounded_ex,entry_bounded. Qed.
Lemma certificate_rename N W T A i k f : rename_formula f (certificate N W T A i k)=
  certificate (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f i) (rename_term f k).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite entry_rename,?exponent_rename,!rename_shift;reflexivity. Qed.
Lemma certificate_subst N W T A i k s : subst_formula s (certificate N W T A i k)=
  certificate (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s i) (subst_term s k).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite entry_subst,?exponent_subst,!lift_shift;reflexivity. Qed.
Definition introduce G N W T A i k E (HE:derives G (entry N W T A i k E)) : derives G (certificate N W T A i k).
Proof.
  apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero];rewrite entry_subst,?exponent_subst;
    cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.extend_right|eapply and_left;exact HE]|exact HE].
Defined.
Lemma point_bounded N W T A i k : bounded (point N W T A i k).
Proof. apply bounded_imp;[constructor|apply certificate_bounded]. Qed.
Lemma point_rename N W T A i k f : rename_formula f (point N W T A i k)=
  point (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f i) (rename_term f k).
Proof. unfold point;cbn [rename_formula rename_term];rewrite certificate_rename;reflexivity. Qed.
Lemma point_subst N W T A i k s : subst_formula s (point N W T A i k)=
  point (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s i) (subst_term s k).
Proof. unfold point;cbn [subst_formula subst_term];rewrite certificate_subst;reflexivity. Qed.
Lemma at_bounded N W T A k : bounded (at_code N W T A k).
Proof. apply bounded_all,point_bounded. Qed.
Lemma at_rename N W T A k f : rename_formula f (at_code N W T A k)=
  at_code (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A) (rename_term f k).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst N W T A k s : subst_formula s (at_code N W T A k)=
  at_code (subst_term s N) (subst_term s W) (subst_term s T) (subst_term s A) (subst_term s k).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst N W T A k : inst k (property N W T A)=at_code N W T A k.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename N W T A f : rename_formula (lift_rename f) (property N W T A)=
  property (rename_term f N) (rename_term f W) (rename_term f T) (rename_term f A).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property N W T A : past (property N W T A)=
  before (property (shift_term N) (shift_term W) (shift_term T) (shift_term A)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G N W T A i k (HP:derives G (at_code N W T A k))
  (HI:derives G (Le i N)) (HK:derives G (Le (Add i k) N)) : derives G (certificate N W T A i k).
Proof.
  pose proof (all_elim G _ i HP) as H;cbn [inst subst_formula subst_term replace_zero] in H;
    rewrite point_subst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HI) HK).
Defined.
Definition prior_value G N W T A k j (HP:derives G (before (property N W T A) k))
  (HJ:derives G (Le (Succ j) k)) : derives G (at_code N W T A j).
Proof. pose proof (use_row G _ k j HP HJ) as H;rewrite property_inst in H;exact H. Defined.
Definition length_equal G N W T A i k l (HE:derives G (Eq k l)) (HP:derives G (certificate N W T A i k)) :
  derives G (certificate N W T A i l).
Proof.
  pose proof (eq_subst G k l (certificate (shift_term N) (shift_term W) (shift_term T) (shift_term A) (shift_term i) (Var 0))) as H.
  unfold inst in H;rewrite !certificate_subst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
End ArithmeticVariableListSyntax.
Print Assumptions ArithmeticVariableListSyntax.certificate_bounded.
Print Assumptions ArithmeticVariableListSyntax.introduce.
Print Assumptions ArithmeticVariableListSyntax.use_at.

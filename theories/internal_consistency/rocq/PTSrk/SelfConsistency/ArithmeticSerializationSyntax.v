(** A bounded binary witness retains positivity, the actual bit-length law,
    a source-code length bound and the original Binary fact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes
  ArithmeticNaturalTotality ArithmeticSerializationBounds.
Module ArithmeticSerializationSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes
  ArithmeticSerializationBounds.ArithmeticSerializationBounds.
Definition point W T t b d:=And (Le (Succ Zero) b) (And (Le d (ambient t))
  (And (Le (Succ b) (Exp (Succ d))) (fact T (Succ W) Binary [t;b;d]))).
Definition certificate W T t:=exists_block 2 (Exp (exponent t))
  (point (up 2 W) (up 2 T) (up 2 t) (Var 1) (Var 0)).
Lemma point_bounded W T t b d : bounded (point W T t b d).
Proof. unfold point;repeat first [apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma certificate_bounded W T t : bounded (certificate W T t).
Proof. apply bounded_ex,bounded_ex,point_bounded. Qed.
Lemma point_rename W T t b d f : rename_formula f (point W T t b d)=
  point (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f b) (rename_term f d).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticNaturalTotality.ambient_rename,fact_rename;reflexivity. Qed.
Lemma point_subst W T t b d s : subst_formula s (point W T t b d)=
  point (subst_term s W) (subst_term s T) (subst_term s t) (subst_term s b) (subst_term s d).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticNaturalTotality.ambient_subst,fact_subst;reflexivity. Qed.
Lemma certificate_rename W T t f : rename_formula f (certificate W T t)=
  certificate (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold certificate;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];rewrite exponent_rename;reflexivity. Qed.
Lemma certificate_subst W T t s : subst_formula s (certificate W T t)=
  certificate (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold certificate;rewrite block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];rewrite exponent_subst;reflexivity. Qed.
Lemma certificate_inst W T t : inst t (certificate (shift_term W) (shift_term T) (Var 0))=certificate W T t.
Proof. unfold inst;rewrite certificate_subst,!instantiate_shift_term;reflexivity. Qed.
Definition input_equal G W T t u (HE:derives G (Eq t u)) (HC:derives G (certificate W T t)) :
  derives G (certificate W T u).
Proof. pose proof (eq_subst G t u (certificate (shift_term W) (shift_term T) (Var 0))) as H;
  rewrite !certificate_inst in H;exact (H HE HC). Defined.
Definition introduce G W T t b d (HP:derives G (point W T t b d)) : derives G (certificate W T t).
Proof.
  unfold certificate;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>d|_=>b end)).
  - intros [|[|z]] Hz;try lia;eapply transitive;[apply extend_right| |apply extend_right|].
    + apply length_envelope;eapply and_left;eapply and_right;exact HP.
    + eapply binary_envelope;[eapply and_left;eapply and_right;exact HP|
        eapply and_left;eapply and_right;eapply and_right;exact HP].
  - rewrite point_subst,!assign_up;exact HP.
Defined.
End ArithmeticSerializationSyntax.
Print Assumptions ArithmeticSerializationSyntax.introduce.

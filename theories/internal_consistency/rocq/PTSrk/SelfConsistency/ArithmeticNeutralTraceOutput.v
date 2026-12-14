(** An actual neutral-readback output carries its bounded literal certificate,
    the intermediate trace and the exact expansion count in separate tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticHeadReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram.
Module ArithmeticNeutralTraceOutput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope.
Definition point B W H Z K i n t q j v d:=And (envelope (exponent B q) d)
 (And (ArithmeticReadbackTraceProgram.fact W H true (exponent B i) n t d v) (ArithmeticReadbackCostProgram.fact Z K true d j)).
Definition result B W H Z K i n t q j v:=BEx (Exp (exponent B q))
 (point (shift_term B) (shift_term W) (shift_term H) (shift_term Z) (shift_term K) (shift_term i)
 (shift_term n) (shift_term t) (shift_term q) (shift_term j) (shift_term v) (Var 0)).
Lemma point_bounded B W H Z K i n t q j v d : bounded (point B W H Z K i n t q j v d).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticReadbackTraceProgram.fact_bounded|apply ArithmeticReadbackCostProgram.fact_bounded]]. Qed.
Lemma result_bounded B W H Z K i n t q j v : bounded (result B W H Z K i n t q j v).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename B W H Z K i n t q j v d f : rename_formula f (point B W H Z K i n t q j v d)=
 point (rename_term f B) (rename_term f W) (rename_term f H) (rename_term f Z) (rename_term f K)
 (rename_term f i) (rename_term f n) (rename_term f t) (rename_term f q) (rename_term f j) (rename_term f v) (rename_term f d).
Proof. unfold point;cbn [rename_formula];rewrite envelope_rename,ArithmeticReadbackTraceProgram.fact_rename,ArithmeticReadbackCostProgram.fact_rename,!exponent_rename;reflexivity. Qed.
Lemma point_subst B W H Z K i n t q j v d f : subst_formula f (point B W H Z K i n t q j v d)=
 point (subst_term f B) (subst_term f W) (subst_term f H) (subst_term f Z) (subst_term f K)
 (subst_term f i) (subst_term f n) (subst_term f t) (subst_term f q) (subst_term f j) (subst_term f v) (subst_term f d).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticNaturalTotality.envelope_subst,ArithmeticReadbackTraceProgram.fact_subst,ArithmeticReadbackCostProgram.fact_subst,!exponent_subst;reflexivity. Qed.
Lemma result_rename B W H Z K i n t q j v f : rename_formula f (result B W H Z K i n t q j v)=
 result (rename_term f B) (rename_term f W) (rename_term f H) (rename_term f Z) (rename_term f K)
 (rename_term f i) (rename_term f n) (rename_term f t) (rename_term f q) (rename_term f j) (rename_term f v).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename;
 cbn [rename_term lift_rename];rewrite ?exponent_rename,!rename_shift;reflexivity. Qed.
Lemma result_subst B W H Z K i n t q j v f : subst_formula f (result B W H Z K i n t q j v)=
 result (subst_term f B) (subst_term f W) (subst_term f H) (subst_term f Z) (subst_term f K)
 (subst_term f i) (subst_term f n) (subst_term f t) (subst_term f q) (subst_term f j) (subst_term f v).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite point_subst;
 cbn [subst_term lift_subst];rewrite ?exponent_subst,!lift_shift;reflexivity. Qed.
Definition introduce G B W H Z K i n t q j v d (HD:derives G (envelope (exponent B q) d))
 (HT:derives G (ArithmeticReadbackTraceProgram.fact W H true (exponent B i) n t d v))
 (HC:derives G (ArithmeticReadbackCostProgram.fact Z K true d j)) : derives G (result B W H Z K i n t q j v).
Proof. apply (ex_intro _ _ d);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite ?exponent_subst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply extend_right|exact HD]|apply and_intro;[exact HD|apply and_intro;assumption]]. Defined.
Definition budget_enlarge G B W H Z K i n t q p j v (HQ:derives G (Le q p))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K i n t p j v).
Proof.
 pose proof (renaming _ _ S HQ) as PQ;cbn [rename_formula] in PQ.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename.
 eapply introduce.
 - eapply enlarge;[apply monotone;apply under;exact PQ|eapply and_left;eapply and_right;apply here].
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition count_equal G B W H Z K i n t q j k v (HE:derives G (Eq j k))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K i n t q k v).
Proof.
 pose proof (eq_subst G j k (result (shift_term B) (shift_term W) (shift_term H) (shift_term Z) (shift_term K)
 (shift_term i) (shift_term n) (shift_term t) (shift_term q) (Var 0) (shift_term v))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition budget_equal G B W H Z K i n t q p j v (HE:derives G (Eq q p))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K i n t p j v).
Proof. eapply budget_enlarge;[eapply right_equality;[exact HE|apply reflexive]|exact HR]. Defined.
Definition source_equal G B W H Z K i n t s q j v (HE:derives G (Eq t s))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K i n s q j v).
Proof.
 pose proof (eq_subst G t s (result (shift_term B) (shift_term W) (shift_term H) (shift_term Z) (shift_term K)
 (shift_term i) (shift_term n) (Var 0) (shift_term q) (shift_term j) (shift_term v))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
End ArithmeticNeutralTraceOutput.
Print Assumptions ArithmeticNeutralTraceOutput.introduce.
Print Assumptions ArithmeticNeutralTraceOutput.budget_enlarge.
Print Assumptions ArithmeticNeutralTraceOutput.source_equal.

(** Construct the finite trace table and the literal trace of an accepted
    original readback. The default envelope is obtained numerically in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticFiniteSetActions ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticNumericEnvelopes ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceCoverage.
Module ArithmeticReadbackTraceModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram ArithmeticReadbackTraceCarrier.ArithmeticReadbackTraceCarrier.
Definition point B T e normal n t d v U:=And (model (limit B e) T (Succ B) U) (fact (limit B e) U normal e n t d v).
Definition package B T e normal n t d v:=BEx (capacity (Succ (limit B e)))
 (point (shift_term B) (shift_term T) (shift_term e) normal (shift_term n) (shift_term t) (shift_term d) (shift_term v) (Var 0)).
Lemma point_bounded B T e normal n t d v U : bounded (point B T e normal n t d v U).
Proof. apply bounded_and;[apply model_bounded|apply fact_bounded]. Qed.
Lemma package_bounded B T e normal n t d v : bounded (package B T e normal n t d v).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename B T e normal n t d v U f : rename_formula f (point B T e normal n t d v U)=
 point (rename_term f B) (rename_term f T) (rename_term f e) normal
 (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f v) (rename_term f U).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,fact_rename;cbn [rename_term];rewrite !limit_rename;reflexivity. Qed.
Lemma point_subst B T e normal n t d v U f : subst_formula f (point B T e normal n t d v U)=
 point (subst_term f B) (subst_term f T) (subst_term f e) normal
 (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f v) (subst_term f U).
Proof. unfold point;cbn [subst_formula];rewrite model_subst,fact_subst;cbn [subst_term];rewrite !limit_subst;reflexivity. Qed.
Lemma package_rename B T e normal n t d v f : rename_formula f (package B T e normal n t d v)=
 package (rename_term f B) (rename_term f T) (rename_term f e) normal
 (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f v).
Proof. unfold package,BEx,capacity;cbn [rename_formula rename_term];rewrite point_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G B T e normal n t d v U
 (HB:derives G (Le U (capacity (Succ (limit B e)))))
 (HM:derives G (model (limit B e) T (Succ B) U)) (HF:derives G (fact (limit B e) U normal e n t d v)) :
 derives G (package B T e normal n t d v).
Proof.
 apply (ex_intro _ _ U);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition construct G normal V R m T e n t d v
 (MT:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (HE:derives G (envelope e V))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;v])) :
 derives G (package V T e normal n t d v).
Proof.
 pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ S HF) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (renaming _ _ S HE) as PE;rewrite envelope_rename in PE.
 eapply ex_elim;[exact (ArithmeticReadbackTraceProgram.exists_model G (limit V e) T (Succ V))|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce.
 - eapply and_left;apply here.
 - eapply and_right;apply here.
 - eapply ArithmeticReadbackTraceCoverage.readback_trace;
   [apply under;exact PT|eapply and_right;apply here|apply under;exact PE|apply reflexive|apply under;exact PF].
Defined.
Definition from_readback G normal V R m T n t d v
 (MT:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;v])) :
 derives G (package V T (ArithmeticNumericEnvelopes.ambient V) normal n t d v).
Proof. eapply construct;[exact MT|apply ArithmeticNumericEnvelopes.value_envelope|exact HF]. Defined.
End ArithmeticReadbackTraceModels.
Print Assumptions ArithmeticReadbackTraceModels.construct.
Print Assumptions ArithmeticReadbackTraceModels.from_readback.

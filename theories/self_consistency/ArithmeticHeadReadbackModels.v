(** Construct the one larger finite normal model and an actual readback of
    the path's source. No target readback or totality is a model premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence
 ArithmeticHeadPathProgram ArithmeticWorkerConstructionModelActions ArithmeticHeadReadbackEnvelope ArithmeticHeadReadbackOutput ArithmeticHeadReadback.
Module ArithmeticHeadReadbackModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope
 ArithmeticHeadReadbackOutput.ArithmeticHeadReadbackOutput.
Definition point B R m n t j v U:=And (model (limit B) R m U (Succ (limit B)))
 (certificate B (limit B) U n t j v).
Definition package B R m n t j v:=BEx (capacity (Succ (limit B)))
 (point (shift_term B) (shift_term R) (shift_term m) (shift_term n) (shift_term t) (shift_term j) (shift_term v) (Var 0)).
Lemma point_bounded B R m n t j v U : bounded (point B R m n t j v U).
Proof. apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|apply certificate_bounded]. Qed.
Lemma package_bounded B R m n t j v : bounded (package B R m n t j v).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename B R m n t j v U f : rename_formula f (point B R m n t j v U)=
 point (rename_term f B) (rename_term f R) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f v) (rename_term f U).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,certificate_rename;cbn [rename_term];rewrite !limit_rename;reflexivity. Qed.
Lemma point_subst B R m n t j v U f : subst_formula f (point B R m n t j v U)=
 point (subst_term f B) (subst_term f R) (subst_term f m) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f v) (subst_term f U).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticWorkerConstructionModelActions.normalized_subst,certificate_subst;cbn [subst_term];rewrite !limit_subst;reflexivity. Qed.
Lemma package_rename B R m n t j v f : rename_formula f (package B R m n t j v)=
 package (rename_term f B) (rename_term f R) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f v).
Proof.
 unfold package,BEx,capacity;cbn [rename_formula rename_term];rewrite point_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity.
Qed.
Definition introduce G B R m n t j v U
 (HB:derives G (Le U (capacity (Succ (limit B)))))
 (HM:derives G (model (limit B) R m U (Succ (limit B))))
 (HR:derives G (certificate B (limit B) U n t j v)) : derives G (package B R m n t j v).
Proof.
 apply (ex_intro _ _ U);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition construct G V H N T R m j n t u d v
 (MT:derives G (model N R m T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HR:derives G (fact T (Succ N) ReadN [n;u;d;v])) : derives G (package (Add V N) R m n t j v).
Proof.
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (renaming _ _ S HF) as PF;rewrite ArithmeticHeadPathProgram.fact_rename in PF.
 pose proof (renaming _ _ S HR) as PR;rewrite fact_rename in PR;cbn [map rename_term] in PR.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (limit (Add V N)) R m (Succ (limit (Add V N))))|].
 unfold shift_formula;rewrite package_rename;cbn [rename_term].
 match goal with |-derives ?C _=>assert (PM:derives C
 (model (limit (Add (shift_term V) (shift_term N))) (shift_term R) (shift_term m) (Var 0)
 (Succ (limit (Add (shift_term V) (shift_term N)))))) end.
 { eapply and_right;apply here. }
 eapply introduce.
 - eapply and_left;apply here.
 - exact PM.
 - eapply ArithmeticHeadReadback.backward;
   [apply under;exact PT|exact PM|apply reflexive|apply under;exact PH|apply under;exact PF|apply under;exact PR].
Defined.
End ArithmeticHeadReadbackModels.
Print Assumptions ArithmeticHeadReadbackModels.construct.

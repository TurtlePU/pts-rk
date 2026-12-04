From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyWalkBudget ArithmeticOriginalStepProgram ArithmeticFiniteSetActions ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation ArithmeticFusedZeroFrameWitnesses ArithmeticDigitSubstitution.
Module ArithmeticGreedyWalkWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation region:=ArithmeticGreedyWalkBudget.region.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Definition width (p:nat->term) t:=region (radius p) t.
Definition original (p:nat->term) t X:=ArithmeticOriginalStepProgram.model (width p t) (p 1) (Succ(p 2)) X.
Definition traveled p n t u X:=walk (width p t) X n t u t.
Definition point p n t u X:=And (original p t X) (traveled p n t u X).
Definition certificate p n t u:=BEx (cap (Succ(width p t))) (point (ren S p) (shift_term n) (shift_term t) (shift_term u) (Var 0)).
Lemma width_rename p t f:rename_term f (width p t)=width (ren f p) (rename_term f t). Proof. reflexivity. Qed.
Lemma width_subst p t f:subst_term f (width p t)=width (sub f p) (subst_term f t). Proof. reflexivity. Qed.
Lemma original_rename p t X f:rename_formula f (original p t X)=original (ren f p) (rename_term f t) (rename_term f X).
Proof. unfold original;rewrite ArithmeticOriginalStepProgram.model_rename;reflexivity. Qed.
Lemma traveled_rename p n t u X f:rename_formula f (traveled p n t u X)=traveled (ren f p) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f X).
Proof. unfold traveled;rewrite ArithmeticNormalHistorySyntax.result_rename;reflexivity. Qed.
Lemma point_rename p n t u X f:rename_formula f (point p n t u X)=point (ren f p) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f X).
Proof. unfold point;cbn [rename_formula];rewrite original_rename,traveled_rename;reflexivity. Qed.
Lemma point_subst p n t u X f:subst_formula f (point p n t u X)=point (sub f p) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f X).
Proof. unfold point,original,traveled;cbn [subst_formula];rewrite ArithmeticOriginalStepProgram.model_subst,ArithmeticNormalHistorySyntax.result_subst;reflexivity. Qed.
Lemma point_ext p q n t u X (E:forall j,p j=q j):point p n t u X=point q n t u X. Proof. unfold point,original,traveled,width,radius;repeat rewrite E;reflexivity. Qed.
Lemma certificate_ext p q n t u (E:forall j,p j=q j):certificate p n t u=certificate q n t u.
Proof. unfold certificate,width,radius;rewrite (E 0),(E 4);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma certificate_rename p n t u f:rename_formula f (certificate p n t u)=certificate (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;f_equal;f_equal;apply point_ext;intro j;apply rename_shift. Qed.
Lemma certificate_subst p n t u f:subst_formula f (certificate p n t u)=certificate (sub f p) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite point_subst,!ArithmeticDigitSubstitution.lift_shift;f_equal;f_equal;apply point_ext;intro j;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma certificate_bounded p n t u:bounded (certificate p n t u). Proof. apply bounded_ex;unfold point;apply bounded_and;[apply ArithmeticOriginalStepProgram.model_bounded|apply ArithmeticNormalHistorySyntax.result_bounded]. Qed.
Definition with_model G p n t u (go:forall K f,mv G K f->forall X,derives K (original (ren f p) (rename_term f t) X)->derives K (traveled (ren f p) (rename_term f n) (rename_term f t) (rename_term f u) X)):derives G (certificate p n t u).
Proof.
 pose proof (ArithmeticOriginalStepProgram.exists_model G (width p t) (p 1) (Succ(p 2))) as H;eapply ex_elim;[exact H|].
 unfold shift_formula;rewrite certificate_rename;match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) S) by (intros Y D;apply under,renaming;exact D) end.
 apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula subst_term replace_zero];rewrite point_subst,!instantiate_shift_term,(point_ext _ (ren S p) _ _ _ _ (fun j=>instantiate_shift_term (Var 0) (shift_term(p j)))).
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|eapply (go _ S m (Var 0));eapply and_right;apply here]].
Defined.
Definition open G p n t u Z (C:derives G (certificate p n t u))
 (go:forall K f,mv G K f->forall X,derives K (original (ren f p) (rename_term f t) X)->derives K (traveled (ren f p) (rename_term f n) (rename_term f t) (rename_term f u) X)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact C|];match goal with |-derives (?A::?D) _=>assert (m:mv G (A::D) S) by (intros Y E;apply under,renaming;exact E) end;eapply (go _ S m (Var 0));[eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here]. Defined.
Definition change G p n t v u (E:derives G (Eq t v)) (H:derives G (certificate p n t u)):derives G (certificate p n v u).
Proof. pose proof (eq_subst G t v (certificate (ren S p) (shift_term n) (Var 0) (shift_term u))) as P;unfold inst in P;rewrite !certificate_subst,!instantiate_shift_term,(certificate_ext _ p _ _ _ (fun j=>instantiate_shift_term t (p j))),(certificate_ext _ p _ _ _ (fun j=>instantiate_shift_term v (p j))) in P;exact (P E H). Defined.
Definition identity G p n t u (O:derives G (ArithmeticParallelPassObservation.obs p n t u)) (E:derives G (Eq t u)):derives G (certificate p n t u).
Proof. apply with_model;intros K f m X M;eapply ArithmeticNormalHistoryConstructors.stopped;[exact (m _ E)|];eapply ArithmeticGreedyWalkBudget.member;pose proof (m _ O) as o;rewrite ArithmeticParallelPassObservation.obs_rename in o;exact (ArithmeticParallelPassViewSyntax.field K (ren f p) _ _ _ 2 o). Defined.
End ArithmeticGreedyWalkWitness.
Print Assumptions ArithmeticGreedyWalkWitness.with_model.

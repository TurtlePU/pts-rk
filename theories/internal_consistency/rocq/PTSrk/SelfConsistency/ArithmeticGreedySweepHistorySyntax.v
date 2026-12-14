(** The reverse sweep ledger and the accumulated original contractions share
    a fixed depth. Each of the first i sweeps uses at most the sweep carrier
    many contractions. The initial digit of an empty ledger may be larger. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticGreedyWalkWitness ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticOriginalStepProgram.
Module ArithmeticGreedySweepHistorySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation result:=ArithmeticNormalHistorySyntax.result.
Definition fee (p:nat->term) i:=Mul (p 0) i.
Definition carrier (p:nat->term):=Add (ArithmeticGreedyWalkWitness.width p (p 0)) (Add (Exp (Succ (p 0))) (fee p (p 11))).
Definition models (p:nat->term):=And (ArithmeticParallelPassObservation.frame p)
 (ArithmeticOriginalStepProgram.model (carrier p) (p 1) (Succ (p 2)) (p 13)).
Definition trace (p:nat->term):=ArithmeticNormalHistorySyntax.history (p 0) (p 5) (p 8) (p 9) (p 10) (p 11) (p 12).
Definition digit (p:nat->term) i z:=digitF (p 12) (Succ (p 0)) i z.
Definition path (p:nat->term) i z:=result (carrier p) (p 13) (p 8) z (p 10) (fee p i).
Definition point p i z:=Imp (Le i (p 11)) (Imp (digit p i z) (path p i z)).
Definition level p i:=BAll (Exp(Succ(p 0))) (point (ren S p) (shift_term i) (Var 0)).
Definition property p:=level (ren S p) (Var 0).
Lemma models_rename p f:rename_formula f (models p)=models (ren f p).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticParallelPassObservation.frame_rename,ArithmeticOriginalStepProgram.model_rename;reflexivity. Qed.
Lemma digit_rename p i z f:rename_formula f (digit p i z)=digit (ren f p) (rename_term f i) (rename_term f z).
Proof. apply bounded_digit_rename. Qed.
Lemma trace_rename p f:rename_formula f (trace p)=trace (ren f p).
Proof. apply ArithmeticNormalHistorySyntax.history_rename. Qed.
Lemma path_rename p i z f:rename_formula f (path p i z)=path (ren f p) (rename_term f i) (rename_term f z).
Proof. unfold path;rewrite ArithmeticNormalHistorySyntax.result_rename;reflexivity. Qed.
Lemma point_rename p i z f:rename_formula f (point p i z)=point (ren f p) (rename_term f i) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite digit_rename,path_rename;reflexivity. Qed.
Lemma point_subst p i z f:subst_formula f (point p i z)=point (sub f p) (subst_term f i) (subst_term f z).
Proof. unfold point,digit,path;cbn [subst_formula];rewrite bounded_digit_subst,ArithmeticNormalHistorySyntax.result_subst;reflexivity. Qed.
Lemma point_ext p q i z (E:forall j,p j=q j):point p i z=point q i z.
Proof. unfold point,digit,path,carrier,fee,ArithmeticGreedyWalkWitness.width,ArithmeticParallelPassViewSyntax.radius;repeat rewrite E;reflexivity. Qed.
Lemma level_ext p q i (E:forall j,p j=q j):level p i=level q i.
Proof. unfold level;rewrite(E 0);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma level_rename p i f:rename_formula f (level p i)=level (ren f p) (rename_term f i).
Proof. unfold level,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;f_equal;f_equal;apply point_ext;intro j;apply rename_shift. Qed.
Lemma level_subst p i f:subst_formula f (level p i)=level (sub f p) (subst_term f i).
Proof. unfold level,BAll;cbn [subst_formula subst_term];rewrite point_subst,!ArithmeticDigitSubstitution.lift_shift;f_equal;f_equal;apply point_ext;intro j;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma inst_property p i:inst i (property p)=level p i.
Proof. unfold property,inst;rewrite level_subst;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma next_property p:subst_formula next_subst (property p)=level (ren S p) (Succ(Var 0)).
Proof. unfold property;rewrite level_subst;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma level_bounded p i:bounded (level p i).
Proof. apply bounded_all;unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply digit_bounded|apply ArithmeticNormalHistorySyntax.result_bounded]]. Qed.
Definition use G p i z (P:derives G (level p i)) (I:derives G (Le i (p 11))) (D:derives G (digit p i z)):derives G (path p i z).
Proof. pose proof (all_elim _ _ z P) as h;unfold inst in h;cbn [subst_formula subst_term replace_zero] in h;rewrite point_subst,!instantiate_shift_term,(point_ext _ p _ _ (fun j=>instantiate_shift_term z (p j))) in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)) I) D).
Defined.
Definition build G p i (go:forall K f,move G K f->forall z,derives K (Le (rename_term f i) (rename_term f(p 11)))->derives K (digit (ren f p) (rename_term f i) z)->derives K (path (ren f p) (rename_term f i) z)):derives G (level p i).
Proof. apply all_intro,imp_intro,imp_intro,imp_intro;eapply (go _ S _ (Var 0));[apply under,here|apply here]. Unshelve. intros A X;do 3 apply under;apply renaming;exact X. Defined.
End ArithmeticGreedySweepHistorySyntax.
Print Assumptions ArithmeticGreedySweepHistorySyntax.use.

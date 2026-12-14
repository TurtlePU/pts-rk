From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitBounds ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedyWalkSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Inductive action:=Keep|Left (q:mode)|Right (q:mode).
Definition lift k s x:=match k with Keep=>x|Left q=>binary (tag q) x s|Right q=>binary (tag q) s x end.
Lemma lift_rename k s x f:rename_term f (lift k s x)=lift k (rename_term f s) (rename_term f x). Proof. destruct k;first [reflexivity|apply binary_rename]. Qed.
Lemma lift_subst k s x f:subst_term f (lift k s x)=lift k (subst_term f s) (subst_term f x). Proof. destruct k;first [reflexivity|apply ArithmeticContextInsertionSyntax.binary_subst]. Qed.
Definition lift_equal G k s x y (E:derives G (Eq x y)):derives G (Eq (lift k s x) (lift k s y)).
Proof. destruct k;[exact E|apply binary_equal;[exact E|apply eq_reflexivity]|apply binary_equal;[apply eq_reflexivity|exact E]]. Defined.
Definition at_digit (p:nat->term) i z:=digitF (p 6) (Succ (p 0)) i z.
Definition trace (p:nat->term):=ArithmeticNormalHistorySyntax.history (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6).
Definition suffix k (p:nat->term) z i:=walk (p 7) (p 8) (p 9) (lift k (p 10) z) (p 11) (Add (p 12) i).
Definition point k p i z:=Imp (Le i (p 5)) (Imp (at_digit p i z) (suffix k p z i)).
Definition level k p i:=BAll (Exp(Succ(p 0))) (point k (ren S p) (shift_term i) (Var 0)).
Definition property k p:=level k (ren S p) (Var 0).
Lemma at_rename p i z f:rename_formula f (at_digit p i z)=at_digit (ren f p) (rename_term f i) (rename_term f z). Proof. apply bounded_digit_rename. Qed.
Lemma trace_rename p f:rename_formula f (trace p)=trace (ren f p). Proof. apply ArithmeticNormalHistorySyntax.history_rename. Qed.
Lemma suffix_rename k p z i f:rename_formula f (suffix k p z i)=suffix k (ren f p) (rename_term f z) (rename_term f i).
Proof. unfold suffix;rewrite ArithmeticNormalHistorySyntax.result_rename,lift_rename;reflexivity. Qed.
Lemma point_rename k p i z f:rename_formula f (point k p i z)=point k (ren f p) (rename_term f i) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite at_rename,suffix_rename;reflexivity. Qed.
Lemma point_subst k p i z f:subst_formula f (point k p i z)=point k (sub f p) (subst_term f i) (subst_term f z).
Proof. unfold point,at_digit,suffix;cbn [subst_formula];rewrite bounded_digit_subst,ArithmeticNormalHistorySyntax.result_subst,lift_subst;reflexivity. Qed.
Lemma point_ext k p q i z (E:forall j,p j=q j):point k p i z=point k q i z. Proof. unfold point,at_digit,suffix;repeat rewrite E;reflexivity. Qed.
Lemma level_ext k p q i (E:forall j,p j=q j):level k p i=level k q i. Proof. unfold level;rewrite(E 0);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma level_rename k p i f:rename_formula f (level k p i)=level k (ren f p) (rename_term f i).
Proof. unfold level,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;f_equal;f_equal;apply point_ext;intro j;apply rename_shift. Qed.
Lemma level_subst k p i f:subst_formula f (level k p i)=level k (sub f p) (subst_term f i).
Proof. unfold level,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;f_equal;f_equal;apply point_ext;intro j;apply lift_shift. Qed.
Lemma inst_property k p i:inst i (property k p)=level k p i. Proof. unfold property,inst;rewrite level_subst;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma next_property k p:subst_formula next_subst (property k p)=level k (ren S p) (Succ(Var 0)). Proof. unfold property;rewrite level_subst;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma level_bounded k p i:bounded (level k p i). Proof. apply bounded_all;unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply digit_bounded|apply ArithmeticNormalHistorySyntax.result_bounded]]. Qed.
Definition use G k p i z (P:derives G (level k p i)) (I:derives G (Le i (p 5))) (D:derives G (at_digit p i z)):derives G (suffix k p z i).
Proof. pose proof (all_elim _ _ z P) as h;unfold inst in h;cbn [subst_formula subst_term replace_zero] in h;rewrite point_subst,!instantiate_shift_term,(point_ext k _ p _ _ (fun j=>instantiate_shift_term z (p j))) in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)) I) D).
Defined.
Definition build G k p i (go:forall K f,mv G K f->forall z,derives K (Le (rename_term f i) (rename_term f(p 5)))->derives K (at_digit (ren f p) (rename_term f i) z)->derives K (suffix k (ren f p) z (rename_term f i))):derives G (level k p i).
Proof. apply all_intro,imp_intro,imp_intro,imp_intro;eapply (go _ S _ (Var 0));[apply under,here|apply here]. Unshelve. intros A X;do 3 apply under;apply renaming;exact X. Defined.
End ArithmeticGreedyWalkSyntax.
Print Assumptions ArithmeticGreedyWalkSyntax.use.

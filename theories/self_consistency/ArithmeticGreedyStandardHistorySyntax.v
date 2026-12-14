From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyStandardAdvance ArithmeticGreedyStandardCount ArithmeticAffineIterationEnvelope ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticStandardBoundedPrefix ArithmeticStandardProgram ArithmeticCheckerProgram ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedyStandardHistorySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation prefix:=ArithmeticGreedyStandardAdvance.result.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition digit p i z:=digitF (p 12) (Succ(p 6)) i z.
Definition reach (p:nat->term) z k:=prefix p (p 13) (p 14) z (cap (p 6) k).
Definition goal (p:nat->term):=reach p (p 15) (p 11).
Definition point p i k z:=Imp (Le (Add k i) (p 11)) (Imp (digit p i z) (Imp (reach p z k) (goal p))).
Definition bound (p:nat->term):=Add (p 11) (Exp(Succ(p 6))).
Definition level p i:=alls 2 (bound p) (point (ren (fun j=>2+j) p) (up 2 i) (Var 1) (Var 0)).
Definition property p:=level (ren S p) (Var 0).
Lemma digit_rename p i z f:rename_formula f (digit p i z)=digit (ren f p) (rename_term f i) (rename_term f z). Proof. apply bounded_digit_rename. Qed.
Lemma reach_rename p z k f:rename_formula f (reach p z k)=reach (ren f p) (rename_term f z) (rename_term f k).
Proof. unfold reach;rewrite ArithmeticGreedyStandardAdvance.result_rename;reflexivity. Qed.
Lemma goal_rename p f:rename_formula f (goal p)=goal (ren f p). Proof. apply reach_rename. Qed.
Lemma point_rename p i k z f:rename_formula f (point p i k z)=point (ren f p) (rename_term f i) (rename_term f k) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite digit_rename,reach_rename,goal_rename;reflexivity. Qed.
Lemma reach_subst p z k f:subst_formula f (reach p z k)=reach (sub f p) (subst_term f z) (subst_term f k).
Proof. unfold reach,ArithmeticGreedyStandardAdvance.result;cbn [subst_formula];rewrite fact_subst,ArithmeticStandardBoundedPrefix.result_subst;reflexivity. Qed.
Lemma point_subst p i k z f:subst_formula f (point p i k z)=point (sub f p) (subst_term f i) (subst_term f k) (subst_term f z).
Proof. unfold point,digit,goal;cbn [subst_formula];rewrite bounded_digit_subst,!reach_subst;reflexivity. Qed.
Lemma reach_ext p q z k (E:forall i,p i=q i):reach p z k=reach q z k.
Proof. unfold reach,ArithmeticGreedyStandardAdvance.result;repeat rewrite E;reflexivity. Qed.
Lemma point_ext p q i k z (E:forall i,p i=q i):point p i k z=point q i k z.
Proof. unfold point,digit,goal;repeat rewrite E;rewrite !(@reach_ext p q _ _ E);reflexivity. Qed.
Lemma level_ext p q i (E:forall i,p i=q i):level p i=level q i.
Proof. unfold level,bound;rewrite (E 11),(E 6);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma level_rename p i f:rename_formula f (level p i)=level (ren f p) (rename_term f i).
Proof. unfold level;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma level_subst p i f:subst_formula f (level p i)=level (sub f p) (subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma inst_property p i:inst i (property p)=level p i.
Proof. unfold inst,property;rewrite level_subst;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma next_property p:subst_formula next_subst (property p)=level (ren S p) (Succ(Var 0)).
Proof. unfold property;rewrite level_subst;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma reach_bounded p z k:bounded (reach p z k). Proof. unfold reach,ArithmeticGreedyStandardAdvance.result,ArithmeticStandardBoundedPrefix.result;apply bounded_and;[apply fact_bounded|apply bounded_ex,ArithmeticStandardProgram.fact_bounded]. Qed.
Lemma level_bounded p i:bounded (level p i). Proof. apply alls_bounded;unfold point,goal;repeat first [apply bounded_imp|apply digit_bounded|apply reach_bounded|constructor]. Qed.
Definition use G p i k z (P:derives G (level p i)) (L:derives G (Le (Add k i) (p 11))) (D:derives G (digit p i z)) (H:derives G (reach p z k)):derives G (goal p).
Proof.
 pose (s:=fun j:nat=>match j with 0=>z|_=>k end).
 assert (B:forall j,j<2->derives G (Le (s j) (bound p))).
 {intros [|[|j]] o;[eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]|apply ArithmeticAdditionCancellation.extend_right]|lia]. }
 pose proof (assigned 2 G _ _ s B P) as h;rewrite point_subst,assign_up,(point_ext _ p _ _ _ (fun i=>assign_up 2 s (p i))) in h;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h L) D) H).
Defined.
Definition build G p i (go:forall K f,mv G K f->forall k z,derives K (Le (Add k (rename_term f i)) (rename_term f(p 11)))->derives K (digit (ren f p) (rename_term f i) z)->derives K (reach (ren f p) z k)->derives K (goal (ren f p))):derives G (level p i).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro;eapply (go _ (fun i=>2+i) _ (Var 1) (Var 0));[do 2 apply under;apply here|apply under,here|apply here]. Unshelve. intros A X;do 3 apply under;apply push;exact X. Defined.
End ArithmeticGreedyStandardHistorySyntax.
Print Assumptions ArithmeticGreedyStandardHistorySyntax.use.

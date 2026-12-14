(** Substitution and extensionality for the bounded numerical pass witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedLabelCeiling ArithmeticRankedCompactRows ArithmeticRankedUniformObserver ArithmeticRawExponentBudget ArithmeticStampCeilingRows ArithmeticStampCeilingCompaction ArithmeticStampGuardCompaction ArithmeticGuardedShiftStorage ArithmeticOffsetShiftEnvelopes ArithmeticGuardedStampProgram ArithmeticUniformStampObservers ArithmeticUniformSweepStep ArithmeticRankedSubstitutionResult ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformStampObservers.ArithmeticUniformStampObservers ArithmeticUniformSweepStep.ArithmeticUniformSweepStep.
Local Abbreviation st:=subst_term.
Lemma rank_sub p f:st f (rank_size p)=rank_size (sub f p).
Proof. unfold rank_size,ArithmeticRankedUniformObserver.size,ArithmeticRankedCompactRows.cap,ArithmeticRankedRedexProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;unfold ArithmeticRankedUniformObserver.scalar,ArithmeticRankedUniformObserver.stamps;cbn [map subst_term];rewrite ArithmeticRawExponentBudget.exponent_subst;reflexivity. Qed.
Lemma ceil_sub p f:st f (ceiling_size p)=ceiling_size (sub f p).
Proof. unfold ceiling_size,ArithmeticStampCeilingCompaction.size,ArithmeticStampCeilingRows.size,ArithmeticRankedLabelCeiling.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite rank_sub;reflexivity. Qed.
Lemma guard_sub p f:st f (guard_size p)=guard_size (sub f p).
Proof.
 unfold guard_size,ArithmeticStampGuardCompaction.size.
 change (ArithmeticGuardedShiftStorage.capacity (fun i:nat=>match i with 0=>st f (rank_size p)|4=>st f (ArithmeticOffsetShiftEnvelopes.limit (p 1))|_=>Zero end)=ArithmeticGuardedShiftStorage.capacity (ArithmeticStampGuardCompaction.needed (rank_size (sub f p)) (sub f p 1))).
 rewrite rank_sub,ArithmeticOffsetShiftEnvelopes.limit_subst;reflexivity.
Qed.
Lemma row_sub p d n t l g h f:subst_formula f (row p d n t l g h)=row (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold row;cbn [subst_formula];rewrite ArithmeticRankedRedexProgram.fact_subst,ArithmeticRankedLabelCeiling.actual_subst,ArithmeticGuardedStampProgram.guarded_subst,rank_sub,ceil_sub,guard_sub;reflexivity. Qed.
Lemma transfer_sub B Q S n t l u a f:subst_formula f (transfer B Q S n t l u a)=transfer (st f B) (st f Q) (st f S) (st f n) (st f t) (st f l) (st f u) (st f a).
Proof. unfold transfer;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!lifted_up;reflexivity. Qed.
Lemma carries_sub p n t l u a f:subst_formula f (carries p n t l u a)=carries (sub f p) (st f n) (st f t) (st f l) (st f u) (st f a).
Proof. unfold carries;rewrite transfer_sub,rank_sub,guard_sub;reflexivity. Qed.
Lemma step_sub p d n t l g h u a b f:subst_formula f (step p d n t l g h u a b)=step (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h) (st f u) (st f a) (st f b).
Proof. unfold step,ArithmeticRankedSubstitutionResult.bounds;cbn [subst_formula];rewrite row_sub,carries_sub;reflexivity. Qed.
Lemma row_ext p q d n t l g h (E:forall i,p i=q i):row p d n t l g h=row q d n t l g h.
Proof. unfold row,ceiling_size,guard_size,rank_size;repeat rewrite E;reflexivity. Qed.
Lemma step_ext p q d n t l g h u a b (E:forall i,p i=q i):step p d n t l g h u a b=step q d n t l g h u a b.
Proof. unfold step;rewrite (row_ext _ q _ _ _ _ _ _ E);unfold carries,guard_size,rank_size;repeat rewrite E;reflexivity. Qed.
End ArithmeticUniformSweepActions.

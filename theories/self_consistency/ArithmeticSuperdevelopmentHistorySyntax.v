(** Simultaneous traversal of two literal reverse-digit histories. Each
    induction row reads the same position in both histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSuperdevelopmentHistorySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Definition edge (p:nat->term) x y:=pass (p 10) (p 11) (p 4) x y.
Definition digit (right:bool) (p:nat->term) i x:=digitF (if right then p 7 else p 6) (Succ (if right then p 2 else p 0)) i x.
Definition chain (right:bool) (p:nat->term) x:=ArithmeticNormalHistorySyntax.history (if right then p 2 else p 0) (if right then p 3 else p 1) (p 4) x (if right then p 9 else p 8) (p 5) (if right then p 7 else p 6).
Definition box (p:nat->term):=Add (Exp (Succ (p 0))) (Exp (Succ (p 2))).
Definition point p i x y:=Imp (Le i (p 5)) (Imp (digit false p i x) (Imp (digit true p i y) (Imp (edge p x y) (edge p (p 8) (p 9))))).
Definition level p i:=alls 2 (box p) (point (ren (fun j=>2+j) p) (up 2 i) (Var 1) (Var 0)).
Definition predicate p:=level (ren S p) (Var 0).
Lemma digit_rename r p i x f:rename_formula f (digit r p i x)=digit r (ren f p) (rename_term f i) (rename_term f x).
Proof. destruct r;apply bounded_digit_rename. Qed.
Lemma chain_rename r p x f:rename_formula f (chain r p x)=chain r (ren f p) (rename_term f x).
Proof. destruct r;apply ArithmeticNormalHistorySyntax.history_rename. Qed.
Lemma edge_rename p x y f:rename_formula f (edge p x y)=edge (ren f p) (rename_term f x) (rename_term f y).
Proof. apply ArithmeticWorkerBodyParallelProgram.pass_rename. Qed.
Lemma point_rename p i x y f:rename_formula f (point p i x y)=point (ren f p) (rename_term f i) (rename_term f x) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite !digit_rename,!edge_rename;reflexivity. Qed.
Lemma point_subst p i x y f:subst_formula f (point p i x y)=point (sub f p) (subst_term f i) (subst_term f x) (subst_term f y).
Proof. unfold point,digit,edge;cbn [subst_formula];rewrite !bounded_digit_subst,!ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma point_ext p q i x y (E:forall j,p j=q j):point p i x y=point q i x y.
Proof. unfold point,digit,edge;repeat rewrite E;reflexivity. Qed.
Lemma level_ext p q i (E:forall j,p j=q j):level p i=level q i.
Proof. unfold level,box;rewrite (E 0),(E 2);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma level_rename p i f:rename_formula f (level p i)=level (ren f p) (rename_term f i).
Proof. unfold level;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma level_subst p i f:subst_formula f (level p i)=level (sub f p) (subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma pred_inst p i:inst i (predicate p)=level p i.
Proof. unfold inst,predicate;rewrite level_subst;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma pred_next p:subst_formula next_subst (predicate p)=level (ren S p) (Succ (Var 0)).
Proof. unfold predicate;rewrite level_subst;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma level_bounded p i:bounded (level p i).
Proof. apply alls_bounded;unfold point;repeat first [apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|apply digit_bounded|constructor]. Qed.
Definition use G p i x y (H:derives G (level p i)) (B:derives G (Le i (p 5))) (X:derives G (digit false p i x)) (Y:derives G (digit true p i y)) (E:derives G (edge p x y)):derives G (edge p (p 8) (p 9)).
Proof.
 pose (s:=fun j:nat=>match j with 0=>y|_=>x end).
 assert (D:forall j,j<2->derives G (Le (s j) (box p))).
 {intros [|[|j]] L;[eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range G _ _ _ _ Y)|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range G _ _ _ _ X)|apply ArithmeticAdditionCancellation.extend_right]|lia]. }
 pose proof (assigned 2 G (box p) _ s D H) as P;rewrite point_subst,assign_up,(point_ext _ p _ _ _ (fun i=>assign_up 2 s (p i))) in P.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ P B) X) Y) E).
Defined.
End ArithmeticSuperdevelopmentHistorySyntax.
Print Assumptions ArithmeticSuperdevelopmentHistorySyntax.use.

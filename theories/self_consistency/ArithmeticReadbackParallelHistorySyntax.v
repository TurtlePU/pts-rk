(** A bounded invariant for three equal-length greedy histories at any
    requested common digit. The body history uses the original binder depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticReadbackParallelHistorySyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Inductive component:=whole|left|right.
Definition ix c:=match c with whole=>0|left=>1|right=>2 end.
Definition depth (p:nat->term) mode c:=match c with right=>next mode (p 6)|_=>p 6 end.
Definition dig c (p:nat->term) i x:=digitF (p (8+ix c)) (Succ (p (ix c))) i x.
Definition run (p:nat->term) mode c:=ArithmeticNormalHistorySyntax.history (p (ix c)) (p (3+ix c)) (depth p mode c) (p (18+ix c)) (p (15+ix c)) (p 7) (p (8+ix c)).
Definition step (p:nat->term) mode c x y:=ArithmeticWorkerBodyParallelProgram.pass (p (ix c)) (p (3+ix c)) (depth p mode c) x y.
Definition goal (p:nat->term) mode:=Eq (p 12) (ArithmeticCheckerProgram.binary (tag mode) (p 13) (p 14)).
Definition valid p mode i z x y:=And (Le (p 11) i) (And (Le i (p 7)) (And (dig whole p i z) (And (dig left p i x) (And (dig right p i y) (Eq z (ArithmeticCheckerProgram.binary (tag mode) x y)))))).
Definition box (p:nat->term):=Add (Exp (Succ (p 0))) (Add (Exp (Succ(p 1))) (Exp (Succ(p 2)))).
Definition point p mode i z x y:=Imp (valid p mode i z x y) (goal p mode).
Definition level p mode i:=alls 3 (box p) (point (ren (fun j=>3+j) p) mode (up 3 i) (Var 2) (Var 1) (Var 0)).
Definition pred p mode:=level (ren S p) mode (Var 0).
Lemma dig_rename c p i x f:rename_formula f (dig c p i x)=dig c (ren f p) (rename_term f i) (rename_term f x). Proof. apply bounded_digit_rename. Qed.
Lemma goal_rename p mode f:rename_formula f (goal p mode)=goal (ren f p) mode. Proof. unfold goal;cbn [rename_formula];rewrite binary_rename;reflexivity. Qed.
Lemma step_rename p mode c x y f:rename_formula f (step p mode c x y)=step (ren f p) mode c (rename_term f x) (rename_term f y).
Proof. unfold step;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename;destruct c;cbn [depth];rewrite ?next_rename;reflexivity. Qed.
Lemma run_rename p mode c f:rename_formula f (run p mode c)=run (ren f p) mode c.
Proof. unfold run;rewrite ArithmeticNormalHistorySyntax.history_rename;destruct c;cbn [depth];rewrite ?next_rename;reflexivity. Qed.
Lemma valid_rename p mode i z x y f:rename_formula f (valid p mode i z x y)=valid (ren f p) mode (rename_term f i) (rename_term f z) (rename_term f x) (rename_term f y).
Proof. unfold valid;cbn [rename_formula];rewrite !dig_rename,binary_rename;reflexivity. Qed.
Lemma point_rename p mode i z x y f:rename_formula f (point p mode i z x y)=point (ren f p) mode (rename_term f i) (rename_term f z) (rename_term f x) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite valid_rename,goal_rename;reflexivity. Qed.
Lemma point_subst p mode i z x y f:subst_formula f (point p mode i z x y)=point (sub f p) mode (subst_term f i) (subst_term f z) (subst_term f x) (subst_term f y).
Proof. unfold point,valid,goal,dig;cbn [subst_formula];rewrite !bounded_digit_subst;destruct mode;reflexivity. Qed.
Lemma point_ext p q mode i z x y (E:forall j,p j=q j):point p mode i z x y=point q mode i z x y.
Proof. unfold point,valid,goal,dig;repeat rewrite E;reflexivity. Qed.
Lemma level_ext p q mode i (E:forall j,p j=q j):level p mode i=level q mode i.
Proof. unfold level,box;rewrite (E 0),(E 1),(E 2);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma level_rename p mode i f:rename_formula f (level p mode i)=level (ren f p) mode (rename_term f i).
Proof. unfold level;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma level_subst p mode i f:subst_formula f (level p mode i)=level (sub f p) mode (subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma pred_inst p mode i:inst i (pred p mode)=level p mode i. Proof. unfold inst,pred;rewrite level_subst;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma pred_next p mode:subst_formula next_subst (pred p mode)=level (ren S p) mode (Succ (Var 0)). Proof. unfold pred;rewrite level_subst;apply level_ext;intro j;apply next_shift. Qed.
Lemma level_bounded p mode i:bounded (level p mode i). Proof. apply alls_bounded;unfold point,valid,goal,dig;repeat first [apply bounded_imp|apply bounded_and|apply digit_bounded|constructor]. Qed.
Definition use G p mode i z x y (H:derives G (level p mode i)) (V:derives G (valid p mode i z x y)):derives G (goal p mode).
Proof.
 pose (s:=fun j=>match j with 0=>y|1=>x|_=>z end).
 pose proof (and_right _ _ _ (and_right _ _ _ V)) as d.
 assert (B:forall j,j<3->derives G (Le (s j) (box p))).
 { intros [|[|[|j]]] h;try lia.
   - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range G _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ d))))|eapply transitive;apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range G _ _ _ _ (and_left _ _ _ (and_right _ _ _ d)))|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range G _ _ _ _ (and_left _ _ _ d))|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (assigned 3 G (box p) _ s B H) as P;rewrite point_subst,assign_up,(point_ext _ p _ _ _ _ _ (fun j=>assign_up 3 s (p j))) in P;exact (imp_elim _ _ _ P V).
Defined.
End ArithmeticReadbackParallelHistorySyntax.

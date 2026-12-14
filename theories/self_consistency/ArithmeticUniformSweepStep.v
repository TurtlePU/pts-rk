(** One bottom-up pass retains every ambient variable's selected grade on
    its new decoration. All free-index tests use the fixed history carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedCompactRows ArithmeticSelectedStampProgram ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLexicalNodes ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation bounds:=ArithmeticRankedSubstitutionResult.bounds.
Definition point Q S n t l u a i v:=Imp (And (Le i n) (sel Q S n i t l v)) (sel Q S n i u a v).
Definition transfer B Q S n t l u a:=alls 2 B (point (up 2 Q) (up 2 S) (up 2 n) (up 2 t) (up 2 l) (up 2 u) (up 2 a) (Var 1) (Var 0)).
Definition carries (p:fs) n t l u a:=transfer (rank p) (p 9) (guards p) n t l u a.
Definition step (p:fs) d n t l g h u a b:=And (row p d n u a g b) (And (bounds (Succ d) g h b) (carries p n t l u a)).
Lemma point_ren Q S n t l u a i v f:rename_formula f (point Q S n t l u a i v)=point (rn f Q) (rn f S) (rn f n) (rn f t) (rn f l) (rn f u) (rn f a) (rn f i) (rn f v).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma point_sub Q S n t l u a i v f:subst_formula f (point Q S n t l u a i v)=point (st f Q) (st f S) (st f n) (st f t) (st f l) (st f u) (st f a) (st f i) (st f v).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma transfer_ren B Q S n t l u a f:rename_formula f (transfer B Q S n t l u a)=transfer (rn f B) (rn f Q) (rn f S) (rn f n) (rn f t) (rn f l) (rn f u) (rn f a).
Proof. unfold transfer;rewrite all_block_rename,point_ren,!up_rename;reflexivity. Qed.
Lemma carries_ren p n t l u a f:rename_formula f (carries p n t l u a)=carries (ren f p) (rn f n) (rn f t) (rn f l) (rn f u) (rn f a).
Proof. unfold carries;rewrite transfer_ren,ArithmeticUniformStampObservers.rank_ren,ArithmeticUniformStampObservers.guard_ren;reflexivity. Qed.
Lemma step_ren p d n t l g h u a b f:rename_formula f (step p d n t l g h u a b)=step (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u) (rn f a) (rn f b).
Proof. unfold step,bounds;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.row_ren,carries_ren;reflexivity. Qed.
Lemma step_bounded p d n t l g h u a b:bounded (step p d n t l g h u a b).
Proof. unfold step;apply bounded_and;[apply ArithmeticUniformStampObservers.row_bounded|apply bounded_and;[unfold bounds;repeat constructor|apply alls_bounded;unfold point;apply bounded_imp;[apply bounded_and;[constructor|apply ArithmeticCheckerFacts.fact_bounded]|apply ArithmeticCheckerFacts.fact_bounded]]]. Qed.
Definition use G p n t l u a i v (X:derives G (carries p n t l u a)) (I:derives G (Le i (rank p))) (V:derives G (Le v (rank p))) (N:derives G (Le i n)) (S:derives G (sel (p 9) (guards p) n i t l v)):derives G (sel (p 9) (guards p) n i u a v).
Proof.
 pose (x:=fun j=>nth j [v;i] Zero);assert (bb:forall j,j<2->derives G (Le (x j) (rank p))) by (intros [|[|j]] e;first [exact I|exact V|lia]).
 pose proof (assigned 2 G (rank p) _ x bb X) as r;rewrite point_sub,!assign_up in r;eapply imp_elim;[exact r|apply and_intro;assumption].
Defined.
Definition build G p n t l u a (go:forall K f,ext G K f->forall i v,derives K (Le i (rank (ren f p)))->derives K (Le v (rank (ren f p)))->derives K (Le i (rn f n))->derives K (sel (rn f (p 9)) (guards (ren f p)) (rn f n) i (rn f t) (rn f l) v)->derives K (sel (rn f (p 9)) (guards (ren f p)) (rn f n) i (rn f u) (rn f a) v)):derives G (carries p n t l u a).
Proof.
 apply introduce,imp_intro;match goal with |-derives (?D::?J) _=>pose (f:=fun i=>2+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G (rank p) D);pose proof (here J D) as block end.
 unfold up in *;rewrite ArithmeticUniformStampObservers.guard_ren in *;eapply (go _ f mv (Var 1) (Var 0)).
 - rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (rank p) G 1 ltac:(lia)).
 - rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (rank p) G 0 ltac:(lia)).
 - eapply and_left;exact block.
 - eapply and_right;exact block.
Defined.
Definition identity G p n t l:derives G (carries p n t l t l).
Proof. apply build;intros;assumption. Defined.
End ArithmeticUniformSweepStep.
Print Assumptions ArithmeticUniformSweepStep.build.

(** A bounded sweep witness keeps the same provenance predicate on the
    chosen decoration, with one common pair of numerical witnesses for
    provenance, rank, head price, lexical information and inherited grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepStep ArithmeticUniformSweepActions ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation mv:=ArithmeticUniformSweepStep.step.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition origin A (p:fs) n t l g h:=test A p Zero n t l g h.
Definition tracked A p d n t l g h:=And (row p d n t l g h) (origin A p n t l g h).
(** The source side of a transition occupies the first three slots with
    the original parameter vector directly following it. The two modes of
    the motive select its unary origin or its binary transition invariant. *)
Definition source_slots (p:fs) t l h (i:nat):=match i with 0=>t|1=>l|2=>h|S(S(S k))=>p k end.
Definition edge A p n t l g h u a b:=test A (source_slots p t l h) (Succ Zero) n u a g b.
Lemma edge_ren A p n t l g h u a b f:rename_formula f (edge A p n t l g h u a b)=edge A (ren f p) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u) (rn f a) (rn f b).
Proof. unfold edge;rewrite ArithmeticRankedOccurrenceInduction.test_rename;apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|i]]];reflexivity. Qed.
Lemma edge_sub A p n t l g h u a b f:subst_formula f (edge A p n t l g h u a b)=edge A (sub f p) (st f n) (st f t) (st f l) (st f g) (st f h) (st f u) (st f a) (st f b).
Proof. unfold edge;rewrite ArithmeticRankedOccurrenceInduction.test_subst;apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|i]]];reflexivity. Qed.
Lemma edge_ext A p q n t l g h u a b (E:forall i,p i=q i):edge A p n t l g h u a b=edge A q n t l g h u a b.
Proof. apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|i]]];first [reflexivity|apply E]. Qed.
Definition transition A p n t l g h u a b:=And (origin A p n u a g b) (edge A p n t l g h u a b).
Definition payload A p d n t l g h u a b:=And (mv p d n t l g h u a b) (transition A p n t l g h u a b).
Definition output A p d n t l g h u:=exists_block 2 (rank p) (payload A (ren (fun i=>2+i) p) (up 2 d) (up 2 n) (up 2 t) (up 2 l) (up 2 g) (up 2 h) (up 2 u) (Var 1) (Var 0)).
Lemma origin_ren A p n t l g h f:rename_formula f (origin A p n t l g h)=origin A (ren f p) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. apply ArithmeticRankedOccurrenceInduction.test_rename. Qed.
Lemma tracked_ren A p d n t l g h f:rename_formula f (tracked A p d n t l g h)=tracked A (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold tracked;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.row_ren,origin_ren;reflexivity. Qed.
Lemma tracked_sub A p d n t l g h f:subst_formula f (tracked A p d n t l g h)=tracked A (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold tracked,origin;cbn [subst_formula];rewrite ArithmeticUniformSweepActions.row_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma payload_ren A p d n t l g h u a b f:rename_formula f (payload A p d n t l g h u a b)=payload A (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u) (rn f a) (rn f b).
Proof. unfold payload,transition;cbn [rename_formula];rewrite ArithmeticUniformSweepStep.step_ren,origin_ren,edge_ren;reflexivity. Qed.
Lemma payload_sub A p d n t l g h u a b f:subst_formula f (payload A p d n t l g h u a b)=payload A (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h) (st f u) (st f a) (st f b).
Proof. unfold payload,transition,origin;cbn [subst_formula];rewrite ArithmeticUniformSweepActions.step_sub,ArithmeticRankedOccurrenceInduction.test_subst,edge_sub;reflexivity. Qed.
Lemma payload_ext A p q d n t l g h u a b (E:forall i,p i=q i):payload A p d n t l g h u a b=payload A q d n t l g h u a b.
Proof. unfold payload,transition,origin;rewrite (ArithmeticUniformSweepActions.step_ext _ q _ _ _ _ _ _ _ _ _ E),(ArithmeticRankedOccurrenceInduction.test_ext A _ q _ _ _ _ _ _ E),(edge_ext _ _ q _ _ _ _ _ _ _ _ E);reflexivity. Qed.
Lemma output_ren A p d n t l g h u f:rename_formula f (output A p d n t l g h u)=output A (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u).
Proof. unfold output;rewrite ArithmeticBoundedClauseSyntax.block_rename,payload_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply payload_ext;intro i;apply up_rename. Qed.
Lemma output_sub A p d n t l g h u f:subst_formula f (output A p d n t l g h u)=output A (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h) (st f u).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,payload_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply payload_ext;intro i;apply lifted_up. Qed.
Lemma tracked_ext A p q d n t l g h (E:forall i,p i=q i):tracked A p d n t l g h=tracked A q d n t l g h.
Proof. unfold tracked,origin;rewrite (ArithmeticUniformSweepActions.row_ext _ q _ _ _ _ _ _ E),(ArithmeticRankedOccurrenceInduction.test_ext A _ q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma output_ext A p q d n t l g h u (E:forall i,p i=q i):output A p d n t l g h u=output A q d n t l g h u.
Proof. unfold output;assert (e:rank p=rank q) by (unfold rank;repeat rewrite E;reflexivity);rewrite e;f_equal;apply payload_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma output_bounded A p d n t l g h u:bounded (output A p d n t l g h u).
Proof. apply exists_bounded,bounded_and;[apply ArithmeticUniformSweepStep.step_bounded|apply bounded_and;apply ArithmeticRankedOccurrenceInduction.test_bounded]. Qed.
Definition pack G A p d n t l g h u a b (M:derives G (mv p d n t l g h u a b)) (O:derives G (transition A p n t l g h u a b)):derives G (output A p d n t l g h u).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ M)) as e;pose (v:=fun j=>nth j [b;a] Zero).
 eapply (ArithmeticWitnessAssignments.witnesses G 2 (rank p) _ v).
 - intros [|[|j]] H;try lia;first [exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) _ _ _ _ _ _ 3 e)|exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) _ _ _ _ _ _ 5 e)].
 - rewrite payload_sub,!assign_up,(payload_ext _ _ p _ _ _ _ _ _ _ _ _ (fun i=>assign_up 2 v (p i)));apply and_intro;assumption.
Defined.
Definition open_output G A p d n t l g h u X (E:derives G (output A p d n t l g h u))
 (go:forall K f a b,ext G K f->derives K (payload A (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u) a b)->derives K (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact E];unfold raise;eapply (go _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticUniformSweepWitness.
Print Assumptions ArithmeticUniformSweepWitness.open_output.

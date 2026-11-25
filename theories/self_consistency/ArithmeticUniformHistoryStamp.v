(** A history digit carries its genuine scope and one pair of bounded
    witnesses in the fixed observers. No pass constructs a new carrier for
    the next digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformSweepInduction ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweep ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformHistoryStamp.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation tracked:=ArithmeticUniformSweepWitness.tracked.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation supplied:=ArithmeticUniformSweepSite.supplied.
Definition labels A (p:fs) d n t g:=exists_block 2 (rank p) (tracked A (ren (fun i=>2+i) p) (up 2 d) (up 2 n) (up 2 t) (Var 1) (up 2 g) (Var 0)).
Definition live A p d n t g:=And (scope p n t) (labels A p d n t g).
Lemma live_ext A p q d n t g (E:forall i,p i=q i):live A p d n t g=live A q d n t g.
Proof. unfold live,scope,labels;rewrite (E 1),(E 3);assert (e:rank p=rank q) by (unfold rank;repeat rewrite E;reflexivity);rewrite e;f_equal;f_equal;apply ArithmeticUniformSweepWitness.tracked_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma live_ren A p d n t g f:rename_formula f (live A p d n t g)=live A (ren f p) (rn f d) (rn f n) (rn f t) (rn f g).
Proof. unfold live,scope,labels;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,block_rename,ArithmeticUniformSweepWitness.tracked_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;f_equal;apply ArithmeticUniformSweepWitness.tracked_ext;intro i;apply up_rename. Qed.
Lemma live_sub A p d n t g f:subst_formula f (live A p d n t g)=live A (sub f p) (st f d) (st f n) (st f t) (st f g).
Proof. unfold live,scope,labels;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticGroundHornSyntax.block_subst,ArithmeticUniformSweepWitness.tracked_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;f_equal;apply ArithmeticUniformSweepWitness.tracked_ext;intro i;apply lifted_up. Qed.
Lemma live_bounded A p d n t g:bounded (live A p d n t g).
Proof. apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply exists_bounded,bounded_and;[apply ArithmeticUniformStampObservers.row_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]]. Qed.
Definition pack G A p d n t l g h (S:derives G (scope p n t)) (E:derives G (tracked A p d n t l g h)):derives G (live A p d n t g).
Proof.
 apply and_intro;[exact S|];pose proof (and_left _ _ _ (and_left _ _ _ E)) as mark;pose (v:=fun i=>nth i [h;l] Zero).
 eapply (ArithmeticWitnessAssignments.witnesses G 2 (rank p) _ v).
 - intros [|[|i]] r;first [exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) _ _ _ _ _ _ 3 mark)|exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) _ _ _ _ _ _ 5 mark)|lia].
 - rewrite ArithmeticUniformSweepWitness.tracked_sub,!assign_up,(ArithmeticUniformSweepWitness.tracked_ext _ _ p _ _ _ _ _ _ (fun i=>assign_up 2 v (p i)));exact E.
Defined.
Definition open_live G A p d n t g Z (V:derives G (live A p d n t g))
 (go:forall K f l h,ext G K f->derives K (tracked A (ren f p) (rn f d) (rn f n) (rn f t) l (rn f g) h)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply eliminate;[|eapply and_right;exact V];unfold raise;eapply (go _ (fun i=>2+i) (Var 1) (Var 0) (ArithmeticSourceModelWitnesses.under_block 2 G (rank p) _));apply here. Defined.
Definition from_output G A p d n t l g h u (S:derives G (scope p n u)) (O:derives G (ArithmeticUniformSweepWitness.output A p d n t l g h u)):derives G (live A p d n u g).
Proof.
 eapply ArithmeticUniformSweepWitness.open_output;[exact O|];intros K f a b m E;rewrite live_ren.
 eapply pack;[pose proof (m _ S) as H;unfold scope in H;rewrite ArithmeticCheckerFacts.fact_rename in H;exact H|apply and_intro;[eapply and_left;eapply and_left;exact E|eapply and_left;eapply and_right;exact E]].
Defined.
Theorem advance G A p q d n t u g (laws:rules A) (U:derives G (supplied p q d)) (B:derives G (ArithmeticUniformSweepSite.allowed A p q)) (V:derives G (live A p (Succ d) n t g)) (O:derives G (obs q n t u)):derives G (live A p d n u g).
Proof.
 eapply open_live;[exact V|];intros K f l h m E;rewrite live_ren;pose proof (m _ U) as H;rewrite ArithmeticUniformSweepSite.supplied_ren in H;pose proof (m _ O) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo;pose proof (m _ (and_left _ _ _ V)) as ss;unfold scope in ss;rewrite ArithmeticCheckerFacts.fact_rename in ss.
 eapply from_output;[exact (ArithmeticUniformSweepSite.destination K (ren f p) (ren f q) (rn f d) (rn f n) (rn f t) (rn f u) H ss oo)|pose proof (m _ B) as bb;rewrite ArithmeticUniformSweepSite.allowed_ren in bb;exact (ArithmeticUniformSweep.advance _ _ _ _ _ _ _ _ _ _ _ laws H bb E ss oo)].
Qed.
End ArithmeticUniformHistoryStamp.
Print Assumptions ArithmeticUniformHistoryStamp.advance.

(** Internal induction for a single observed sweep of a decorated term.
    The invariant ranges over all outputs of the actual pass. A local
    constructor receives the two child induction results for its very own
    stamps, in the same preallocated observers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformSweepWitness ArithmeticFinitePointEquality ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation tracked:=ArithmeticUniformSweepWitness.tracked.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition config (p q:fs) c (i:nat):=match i with 0=>rank p|1=>p 4|2=>p 3|3=>Succ(p 1)|4=>c|5=>q 0|6=>q 1|7=>q 2|8=>q 3|9=>q 4|10=>q 5|11=>q 6|12=>q 7|_=>p (i-13) end.
Definition fixed (e:fs) i:=e (13+i).
Definition pass (e:fs) i:=e (5+i).
Definition scope (p:fs) n t:=ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [n;t].
Definition request A (e:fs) d n t l g h u:=And (Eq d (Succ(e 4))) (And (tracked A (fixed e) d n t l g h) (And (scope (fixed e) n t) (obs (pass e) n t u))).
Definition point A (e:fs) d n t l g h u:=Imp (request A e d n t l g h u) (output A (fixed e) (e 4) n t l g h u).
Definition action A (e:fs) d n t l g h:=alls 1 (radius (pass e)) (point A (ren (fun i=>1+i) e) (up 1 d) (up 1 n) (up 1 t) (up 1 l) (up 1 g) (up 1 h) (Var 0)).
Lemma request_ren A e d n t l g h u f:rename_formula f (request A e d n t l g h u)=request A (ren f e) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u).
Proof. unfold request,scope;cbn [rename_formula];rewrite ArithmeticUniformSweepWitness.tracked_ren,ArithmeticCheckerFacts.fact_rename,ArithmeticParallelPassObservation.obs_rename;reflexivity. Qed.
Lemma request_sub A e d n t l g h u f:subst_formula f (request A e d n t l g h u)=request A (sub f e) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h) (st f u).
Proof. unfold request,scope;cbn [subst_formula];rewrite ArithmeticUniformSweepWitness.tracked_sub,ArithmeticCheckerFacts.fact_subst,ArithmeticParallelPassObservation.obs_subst;reflexivity. Qed.
Lemma point_ext A e z d n t l g h u (E:forall i,e i=z i):point A e d n t l g h u=point A z d n t l g h u.
Proof. unfold point,request;rewrite (ArithmeticUniformSweepWitness.tracked_ext A _ (fixed z) _ _ _ _ _ _ (fun i=>E (13+i))),(ArithmeticUniformSweepWitness.output_ext A _ (fixed z) _ _ _ _ _ _ _ (fun i=>E (13+i))).
 unfold scope,fixed,obs,ArithmeticParallelPassObservation.same,ArithmeticParallelPassObservation.fixed,ArithmeticParallelPassObservation.plain,ArithmeticParallelPassObservation.actual,pass;repeat rewrite E;reflexivity. Qed.
Lemma point_ren A e d n t l g h u f:rename_formula f (point A e d n t l g h u)=point A (ren f e) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) (rn f u).
Proof. unfold point;cbn [rename_formula];rewrite request_ren,ArithmeticUniformSweepWitness.output_ren;reflexivity. Qed.
Lemma point_sub A e d n t l g h u f:subst_formula f (point A e d n t l g h u)=point A (sub f e) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h) (st f u).
Proof. unfold point;cbn [subst_formula];rewrite request_sub,ArithmeticUniformSweepWitness.output_sub;reflexivity. Qed.
Definition motive A:=ArithmeticRankedOccurrenceInduction.Motive (action A)
 (fun e d n t l g h=>ltac:(apply alls_bounded,bounded_imp;[unfold request;apply bounded_and;[constructor|apply bounded_and;[apply bounded_and;[apply ArithmeticUniformStampObservers.row_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticParallelPassObservation.obs_bounded]]]|apply ArithmeticUniformSweepWitness.output_bounded]))
 (fun e z d n t l g h E=>ltac:(unfold action,radius,pass;rewrite (E (5+0)),(E (5+4));f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold action;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename))
 (fun e d n t l g h f=>ltac:(unfold action;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up)).
Definition use G A e d n t l g h u (H:derives G (action A e d n t l g h)) (I:derives G (request A e d n t l g h u)):derives G (output A (fixed e) (e 4) n t l g h u).
Proof.
 pose (v:=fun _:nat=>u);assert (B:forall i,i<1->derives G (Le (v i) (radius (pass e)))) by (intros;exact (ArithmeticParallelPassViewSyntax.field G (pass e) n t u 2 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ I))))).
 pose proof (assigned 1 G _ _ v B H) as q;rewrite point_sub in q.
 rewrite !assign_up,(point_ext _ _ e _ _ _ _ _ _ _ (fun i=>assign_up 1 v (e i))) in q;exact (imp_elim _ _ _ q I).
Defined.
Definition build G A e d n t l g h
 (go:forall K f,ext G K f->forall u,derives K (request A (ren f e) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) u)->derives K (output A (fixed (ren f e)) (rn f (e 4)) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h) u)):
 derives G (action A e d n t l g h).
Proof. apply introduce,imp_intro;eapply (go _ S (ArithmeticSourceModelWitnesses.under_block 1 G (radius (pass e)) _) (Var 0));apply here. Defined.
Definition packet A:=ArithmeticFinitePointEquality.Predicate (fun p x=>test A p (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
 (fun p q x y P E=>ltac:(cbn beta;rewrite (E 0),(E 1),(E 2),(E 3),(E 4),(E 5);apply ArithmeticRankedOccurrenceInduction.test_ext;exact P))
 (fun p x f=>ltac:(apply ArithmeticRankedOccurrenceInduction.test_subst)).
Definition move G A p d n t l g h D N T L V H (ed:derives G (Eq d D)) (en:derives G (Eq n N)) (et:derives G (Eq t T)) (el:derives G (Eq l L)) (eg:derives G (Eq g V)) (eh:derives G (Eq h H)) (X:derives G (test A p d n t l g h)):derives G (test A p D N T L V H).
Proof. eapply (ArithmeticFinitePointEquality.transport G (packet A) p (fun i=>nth i [d;n;t;l;g;h] Zero) (fun i=>nth i [D;N;T;L;V;H] Zero) 6);[intros [|[|[|[|[|[|i]]]]]] v;first [assumption|lia]|intros [|[|[|[|[|[|i]]]]]] v;first [lia|destruct i;reflexivity]|exact X]. Defined.
Definition literal G A e:=forall k s,derives G (constraints k s)->data G k e s->ArithmeticRankedOccurrenceInduction.mapped G (motive A) k e s->derives G (action A e (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)).
Theorem run G A e d n t l g h u (M:derives G (model_at e)) (L:forall K f,ext G K f->literal K A (ren f e)) (O:derives G (entry e d n t l g h)) (I:derives G (request A e d n t l g h u)):derives G (output A (fixed e) (e 4) n t l g h u).
Proof. eapply (use G A e d n t l g h u);[|exact I]. eapply (ArithmeticRankedOccurrenceInduction.run G (motive A) e d n t l g h M);[|exact O].
 intros K f m k s dd nn tt ll gg hh fields ed en et el eg eh T F ih R;eapply (move K (motive A) (ren f e) _ _ _ _ _ _ _ _ _ _ _ _ ed en et el eg eh);exact (L K f m k s T F ih).
Qed.
End ArithmeticUniformSweepInduction.
Print Assumptions ArithmeticUniformSweepInduction.run.

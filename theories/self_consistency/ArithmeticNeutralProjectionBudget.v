(** The product projection increases the parallel graph only once. Its three
    carriers and its genuine child inputs fit the common readback allowance. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticFusedZeroBinderPrice ArithmeticProjectedSweepWindow ArithmeticGreedyProjectionObserver ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticGreedyReadbackPrice
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWorkerBodyParallelProgram ArithmeticCallSyntax ArithmeticNeutralTraceReadback.
Module ArithmeticNeutralProjectionBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation it:=iterate.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation graph:=ArithmeticGreedyProjectionObserver.graph.
Local Abbreviation cap:=ArithmeticGreedyProjectionObserver.capacity.
Local Abbreviation small:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation inp:=ArithmeticGreedyReadbackPrice.slots.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Opaque iterate.
Definition calls a:=query a a a.
Lemma calls_sub a f:subst_term f (calls a)=calls (subst_term f a).
Proof. unfold calls,query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma calls_height:height (calls (Var 0))<=96. Proof. vm_compute;lia. Qed.
Definition calls_bound G a:derives G (Le (calls a)(it 96 a)).
Proof. eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ calls_sub eq_refl),reflexive|apply height_monotone;exact calls_height]. Defined.
Definition window q v d e r:=And (Le d (q 0))(And (Le e (q 0))(small q r v)).
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Definition generic G p v d e r Z (GR:derives G (small p r v))
 (g:derives G (Le (p 0)(it 350 v)))(n:derives G (Le (p 4)(it 350 v)))(d0:derives G (Le d (it 350 v)))(e0:derives G (Le e (it 350 v))):derives G (window (graph p (Add d e) Z) v d e r).
Proof.
 pose proof (ArithmeticGreedyProjectionObserver.covers G p (Add d e)) as cv.
 pose proof (and_left _ _ _ cv) as se.
 assert (rad:derives G (Le (radius p)(it 352 v))) by (rewrite (iterate_add 2 350);apply sum_bound;assumption).
 assert (bound:derives G (Le (cap p (Add d e))(it 452 v))).
 { rewrite (iterate_add 2 450);apply sum_bound;[eapply transitive with (t:=it 352 v);[rewrite (iterate_add 2 350);apply sum_bound;assumption|apply height_monotone;lia]|].
   rewrite (iterate_add 2 448);apply sum_bound;[grow rad|rewrite (iterate_add 96 352);eapply transitive;[apply calls_bound|apply monotone;exact rad]]. }
 apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact se]|apply and_intro;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact se]|apply and_intro;[grow bound|exact (and_right _ _ _ GR)]]].
Qed.
Lemma window_ren q v d e r f:rename_formula f (window q v d e r)=window (ArithmeticParallelPassBounds.acted f q)(rename_term f v)(rename_term f d)(rename_term f e)(rename_term f r).
Proof. unfold window,small;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Theorem source G v p d e r Z (r0:derives G (Le r (ArithmeticParallelPassBounds.runs (it 48 v))))
 (d0:derives G (Le d (it 350 v)))(e0:derives G (Le e (it 350 v))):derives G (window (graph (shr (it 48 v) p)(Add d e) Z) v d e r).
Proof.
 pose proof (ArithmeticTypedSourceSuperReplayHeight.graph G (it 48 v)) as g;rewrite <-iterate_add in g.
 pose proof (ArithmeticTypedSourceGreedyReplay.forms_price G (it 48 v)) as f;rewrite <-iterate_add in f.
 pose proof (ArithmeticTypedSourceSuperReplayHeight.syntax G (it 48 v)) as s;rewrite <-iterate_add in s.
 eapply generic;[repeat apply and_intro;first [grow g|grow f|grow s|eapply transitive;[exact r0|grow g]]|grow g|grow f|exact d0|exact e0].
Qed.
End ArithmeticNeutralProjectionBudget.
Print Assumptions ArithmeticNeutralProjectionBudget.source.

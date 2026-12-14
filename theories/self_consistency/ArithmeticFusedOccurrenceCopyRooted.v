(** One witness names the old ranked occurrence, the actual substitution
    and its exact address in both roots of the registered firing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseRenaming ArithmeticStampGuardCompaction ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases
 ArithmeticRankedCompactRows ArithmeticSelectedStampProgram ArithmeticStampCopyProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticOccurrenceCopyDescent ArithmeticCallSyntax ArithmeticFusedOccurrenceCopyAddress ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRooted.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyInduction.observer. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation grd:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation sel p n k t l g:=(ArithmeticSelectedStampProgram.selected(p 9)(grd p)n k t l g). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.

Local Abbreviation width:=ArithmeticFusedOccurrenceCopyActive.width. Local Abbreviation base:=ArithmeticFusedOccurrenceCopyActive.body.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopyActive.box. Local Abbreviation live:=ArithmeticFusedOccurrenceCopyPositionTrack.tracked.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size.
Definition track (e:fs)(n:term)t l (s:fs):=live(e 14)(rank(obs 15 e))(e 15)(e 16)(e 17)(e 18)(s 9)(s 8)(s 0)(s 1)t l.
Definition body Q R e n t l s:=And(base Q R 15 e n t l s)(track e n t l s).
Definition active Q R e n t l:=exists_block 10(width 15 e)(body Q R(ren(fun i=>10+i)e)(up 10 n)(up 10 t)(up 10 l)Var).
Lemma size_ren B f:rn f(size B)=size(rn f B).
Proof. unfold size,ArithmeticFusedOccurrenceCopyPosition.key;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma size_sub B f:st f(size B)=size(st f B).
Proof. unfold size,ArithmeticFusedOccurrenceCopyPosition.key;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma track_ext e z n t l s v(E:forall i,e i=z i)(D:forall i,i<10->s i=v i):track e n t l s=track z n t l v.
Proof. unfold track,rank,obs;repeat rewrite E;repeat rewrite D by lia;reflexivity. Qed.
Lemma track_ren e n t l s f:rename_formula f(track e n t l s)=track(ren f e)(rn f n)(rn f t)(rn f l)(ren f s).
Proof. unfold track,live,ArithmeticFusedOccurrenceCopyPosition.addressed,ArithmeticFusedOccurrenceCopyAddress.span;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyPosition.at_ren,size_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma track_sub e n t l s f:subst_formula f(track e n t l s)=track(sub f e)(st f n)(st f t)(st f l)(sub f s).
Proof. unfold track,live,ArithmeticFusedOccurrenceCopyPosition.addressed,ArithmeticFusedOccurrenceCopyAddress.span;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyPosition.at_sub,size_sub,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma body_ext Q R e z n t l s v(E:forall i,e i=z i)(D:forall i,i<10->s i=v i):body Q R e n t l s=body Q R z n t l v.
Proof. unfold body;rewrite(track_ext e z n t l s v E D);f_equal;apply ArithmeticFusedOccurrenceCopyActive.body_ext;[exact E|intros;apply D;lia]. Qed.
Lemma body_ren Q R e n t l s f:rename_formula f(body Q R e n t l s)=body Q R(ren f e)(rn f n)(rn f t)(rn f l)(ren f s).
Proof. unfold body;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyActive.body_ren,track_ren;reflexivity. Qed.
Lemma body_sub Q R e n t l s f:subst_formula f(body Q R e n t l s)=body Q R(sub f e)(st f n)(st f t)(st f l)(sub f s).
Proof. unfold body;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyActive.body_sub,track_sub;reflexivity. Qed.
Lemma active_ext Q R e z n t l (E:forall i,e i=z i):active Q R e n t l=active Q R z n t l.
Proof. unfold active;rewrite (ArithmeticFusedOccurrenceCopyActive.width_ext 15 _ z E);f_equal;apply body_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma active_ren Q R e n t l f:rename_formula f(active Q R e n t l)=active Q R(ren f e)(rn f n)(rn f t)(rn f l).
Proof. unfold active;rewrite block_rename,body_ren,ArithmeticFusedOccurrenceCopyActive.width_ren,!up_rename;f_equal;apply body_ext;[intro i;apply up_rename|intros i B;unfold ren;cbn [rename_term];rewrite ArithmeticClauseRenaming.lift_many_before by exact B;reflexivity]. Qed.
Lemma active_sub Q R e n t l f:subst_formula f(active Q R e n t l)=active Q R(sub f e)(st f n)(st f t)(st f l).
Proof. unfold active;rewrite ArithmeticGroundHornSyntax.block_subst,body_sub,ArithmeticFusedOccurrenceCopyActive.width_sub,!lifted_up;f_equal;apply body_ext;[intro i;apply lifted_up|intros i B;apply lifts_before;exact B]. Qed.
Definition motive Q R:=ArithmeticRankedOccurrenceInduction.Motive (fun e _ n t l _ _=>active Q R e n t l)
 (fun e d n t l g h=>ltac:(apply exists_bounded;unfold body,base,track,live,ArithmeticFusedOccurrenceCopyPosition.addressed,moves;repeat first[apply ArithmeticUniformStampObservers.row_bounded|apply ArithmeticFusedOccurrenceCopyTreeLive.good_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_le]))
 (fun e z d n t l g h E=>active_ext Q R e z n t l E)
 (fun e d n t l g h f=>active_ren Q R e n t l f)
 (fun e d n t l g h f=>active_sub Q R e n t l f).
Theorem pack G Q R e n t l s(H:derives G(body Q R e n t l s))(root:derives G(Le(e 15)(rank(obs 15 e)))):derives G(active Q R e n t l).
Proof.
 pose(position:=and_right _ _ _ H);pose(prior:=and_left _ _ _ H).
 pose (p:=obs 15 e);pose (old:=and_left _ _ _ (and_left _ _ _ prior));pose (rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ prior))).
 pose (chosen:=and_left _ _ _ rest);pose (action:=and_right _ _ _ rest);pose (cp:=and_left _ _ _ action);pose (copy:=and_right _ _ _ action).
 pose (oldfield:=fun i=>ArithmeticRankedCompactRows.field G(pars p)(s 2)(Succ n)(s 0)(s 1)(s 3)(s 4)i old).
 assert (raw:forall i,derives G(Le(nth i [s 8;s 5;s 0;t]Zero)(box e 0))) by (intros;apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ i cp)).
 assert (mark:derives G(Le(s 6)(box e 2))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 0 copy)).
 assert (grade:derives G(Le(s 7)(grd p))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 4 chosen)).
 assert (B:forall i,i<9->derives G(Le(s i)(width 15 e))).
 { intros i I;destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];try lia.
   1-5:eapply transitive;[first[exact(oldfield 2)|exact(oldfield 3)|exact(oldfield 0)|exact(oldfield 4)|exact(oldfield 5)]|apply ArithmeticAdditionCancellation.extend_right].
   all: eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   3:eapply transitive;[exact grade|apply ArithmeticAdditionCancellation.extend_right].
   all:eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[first[exact(raw 1)|exact mark|exact(raw 0)]|first[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]. }

 assert (all:forall i,i<10->derives G(Le(s i)(width 15 e))).
 { intros i b;destruct (Nat.eq_dec i 9) as [->|neq];[|apply B;lia].
   eapply transitive;[eapply ArithmeticFusedOccurrenceCopyAddress.contained;eapply and_right;eapply and_left;exact position|].
   eapply transitive;[exact root|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply(ArithmeticWitnessAssignments.witnesses G 10(width 15 e)_ s all);rewrite body_sub,!assign_up,(body_ext Q R _ e _ _ _ _ s);[exact H|intro i;apply assign_up|intros i b;apply assign_before;exact b].
Qed.
Definition open_active G Q R e n t l X(H:derives G(active Q R e n t l))
 (go:forall K f s,ext G K f->derives K(body Q R(ren f e)(rn f n)(rn f t)(rn f l)s)->derives K(rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact H];unfold raise;eapply(go _ (fun i=>10+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticFusedOccurrenceCopyRooted.
Print Assumptions ArithmeticFusedOccurrenceCopyRooted.motive.
Print Assumptions ArithmeticFusedOccurrenceCopyRooted.pack.

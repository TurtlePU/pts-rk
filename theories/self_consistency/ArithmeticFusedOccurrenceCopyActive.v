(** An activated descendant has an actual earlier ranked source and its
    hereditary certificate, the lexical selection at this cutoff and the
    joined raw/stamped copy. R records the current shifted replacement.
    All nine witnesses are bounded by the actual contributing tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseRenaming ArithmeticStampGuardCompaction ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases
 ArithmeticRankedCompactRows ArithmeticSelectedStampProgram ArithmeticStampCopyProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActive.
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
Definition box (e:fs)(i:nat):=match i with 0=>e 4|1=>e 5|2=>e 6|_=>e 7 end.
Definition width w e:=let p:=obs w e in Add(rank p)(Add(grd p)(Add(box e 0)(box e 2))).
Definition body Q R w (e:fs)n t l (s:fs):=let p:=obs w e in let N:=Succ n in
 And(row p(s 2)N(s 0)(s 1)(s 3)(s 4))(And(good Q p N(s 0)(s 1))
 (And(test R e(s 8)n(s 5)(s 6)(s 7)Zero)(And(sel p N(s 8)(s 0)(s 1)(s 7))(moves(box e)(s 8)(s 5)(s 6)(s 0)(s 1)t l)))).
Definition active Q R w e n t l:=exists_block 9 (width w e)(body Q R w(ren(fun i=>9+i)e)(up 9 n)(up 9 t)(up 9 l)Var).
Lemma width_ren w e f:rn f(width w e)=width w(ren f e).
Proof. unfold width;cbn [rename_term];rewrite ArithmeticUniformStampObservers.rank_ren,ArithmeticUniformStampObservers.guard_ren;reflexivity. Qed.
Lemma width_sub w e f:st f(width w e)=width w(sub f e).
Proof. unfold width;cbn [subst_term];rewrite ArithmeticUniformSweepActions.rank_sub,ArithmeticUniformSweepActions.guard_sub;reflexivity. Qed.
Lemma width_ext w e z (E:forall i,e i=z i):width w e=width w z.
Proof. unfold width,obs,box,grd,ArithmeticStampGuardCompaction.size,rank;repeat rewrite E;reflexivity. Qed.
Lemma body_ext Q R w e z n t l s v (E:forall i,e i=z i)(B:forall i,i<9->s i=v i):body Q R w e n t l s=body Q R w z n t l v.
Proof.
 unfold body;repeat rewrite B by lia;rewrite (ArithmeticUniformSweepActions.row_ext _ (obs w z) _ _ _ _ _ _ (fun i=>E _)),
 (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ (obs w z) _ _ _ (fun i=>E _)),(ArithmeticRankedOccurrenceInduction.test_ext _ _ z _ _ _ _ _ _ E).
 unfold sel,grd,ArithmeticStampGuardCompaction.size,rank,obs,moves,box,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;repeat rewrite E;reflexivity.
Qed.
Lemma body_ren Q R w e n t l s f:rename_formula f(body Q R w e n t l s)=body Q R w(ren f e)(rn f n)(rn f t)(rn f l)(ren f s).
Proof.
 unfold body;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.row_ren,ArithmeticFusedOccurrenceCopyTreeLive.good_ren,ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity.
Qed.
Lemma body_sub Q R w e n t l s f:subst_formula f(body Q R w e n t l s)=body Q R w(sub f e)(st f n)(st f t)(st f l)(sub f s).
Proof.
 unfold body,moves,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;cbn [subst_formula];
 rewrite ArithmeticUniformSweepActions.row_sub,ArithmeticFusedOccurrenceCopyTreeLive.good_sub,ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticSelectedStampProgram.selected_subst,ArithmeticUniformSweepActions.guard_sub,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst;reflexivity.
Qed.
Lemma active_ext Q R w e z n t l (E:forall i,e i=z i):active Q R w e n t l=active Q R w z n t l.
Proof. unfold active;rewrite (width_ext _ _ z E);f_equal;apply body_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma active_ren Q R w e n t l f:rename_formula f(active Q R w e n t l)=active Q R w(ren f e)(rn f n)(rn f t)(rn f l).
Proof. unfold active;rewrite block_rename,body_ren,width_ren,!up_rename;f_equal;apply body_ext;[intro i;apply up_rename|intros i B;unfold ren;cbn [rename_term];rewrite ArithmeticClauseRenaming.lift_many_before by exact B;reflexivity]. Qed.
Lemma active_sub Q R w e n t l f:subst_formula f(active Q R w e n t l)=active Q R w(sub f e)(st f n)(st f t)(st f l).
Proof. unfold active;rewrite ArithmeticGroundHornSyntax.block_subst,body_sub,width_sub,!lifted_up;f_equal;apply body_ext;[intro i;apply lifted_up|intros i B;apply lifts_before;exact B]. Qed.
Definition motive Q R w:=ArithmeticRankedOccurrenceInduction.Motive (fun e _ n t l _ _=>active Q R w e n t l)
 (fun e d n t l g h=>ltac:(apply exists_bounded;unfold body,moves;repeat first[apply ArithmeticUniformStampObservers.row_bounded|apply ArithmeticFusedOccurrenceCopyTreeLive.good_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and]))
 (fun e z d n t l g h E=>active_ext Q R w e z n t l E)
 (fun e d n t l g h f=>active_ren Q R w e n t l f)
 (fun e d n t l g h f=>active_sub Q R w e n t l f).
Theorem pack G Q R w e n t l s (H:derives G(body Q R w e n t l s)):derives G(active Q R w e n t l).
Proof.
 pose (p:=obs w e);pose (old:=and_left _ _ _ (and_left _ _ _ H));pose (rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))).
 pose (chosen:=and_left _ _ _ rest);pose (action:=and_right _ _ _ rest);pose (cp:=and_left _ _ _ action);pose (copy:=and_right _ _ _ action).
 pose (oldfield:=fun i=>ArithmeticRankedCompactRows.field G(pars p)(s 2)(Succ n)(s 0)(s 1)(s 3)(s 4)i old).
 assert (raw:forall i,derives G(Le(nth i [s 8;s 5;s 0;t]Zero)(box e 0))) by (intros;apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ i cp)).
 assert (mark:derives G(Le(s 6)(box e 2))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 0 copy)).
 assert (grade:derives G(Le(s 7)(grd p))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 4 chosen)).
 assert (B:forall i,i<9->derives G(Le(s i)(width w e))).
 { intros i I;destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];try lia.
   1-5:eapply transitive;[first[exact(oldfield 2)|exact(oldfield 3)|exact(oldfield 0)|exact(oldfield 4)|exact(oldfield 5)]|apply ArithmeticAdditionCancellation.extend_right].
   all: eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   3:eapply transitive;[exact grade|apply ArithmeticAdditionCancellation.extend_right].
   all:eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[first[exact(raw 1)|exact mark|exact(raw 0)]|first[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]. }
 eapply (ArithmeticWitnessAssignments.witnesses G 9(width w e)_ s B);rewrite body_sub,!assign_up,(body_ext Q R w _ e _ _ _ _ s);[exact H|intro i;apply assign_up|intros i b;apply assign_before;exact b].
Qed.
Definition open_active G Q R w e n t l X (H:derives G(active Q R w e n t l))
 (go:forall K f s,ext G K f->derives K(body Q R w(ren f e)(rn f n)(rn f t)(rn f l)s)->derives K(rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>9+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticFusedOccurrenceCopyActive.
Print Assumptions ArithmeticFusedOccurrenceCopyActive.pack.

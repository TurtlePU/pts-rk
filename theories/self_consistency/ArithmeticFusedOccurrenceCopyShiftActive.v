(** At a selected variable, the physical operand may have crossed many
    binders. A shifted occurrence stores its earlier term and rank, with
    literal equality of the stamp and one original offset operation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticRankedUniformObserver ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticOffsetShiftProgram ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftActive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation fs:=(nat->term). Local Abbreviation obs:= (ArithmeticFusedOccurrenceCopyInduction.observer 6).
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition moved (e:fs) k t u:=ArithmeticOffsetShiftProgram.fact(e 8)(Succ(e 6))k(e 9)t u.
Definition scoped(e:fs)m u:=ArithmeticCheckerFacts.fact(e 5)(Succ(e 4))Scope[m;u].
Definition body Q e m u l(s:fs):=let p:=obs e in
 And(ent(pars p)(s 2)(s 0)(s 1)l(s 3)(s 4))(And(good Q p(s 0)(s 1)l)
 (And(Eq m(Add(s 0)(e 9)))(And(Le(s 5)(s 0))(And(moved e(s 5)(s 1)u)(scoped e m u))))).
Definition active Q e m u l:=exists_block 6(rank(obs e))(body Q(ren(fun i=>6+i)e)(up 6 m)(up 6 u)(up 6 l)Var).
Lemma body_ext Q e z m u l s v (E:forall i,e i=z i)(B:forall i,i<6->s i=v i):body Q e m u l s=body Q z m u l v.
Proof.
 unfold body;repeat rewrite B by lia;rewrite (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ (obs z) _ _ _ (fun i=>E _)).
 unfold ent,pars,rank,obs,moved,scoped,ArithmeticRankedUniformObserver.size;repeat rewrite E;reflexivity.
Qed.
Lemma body_ren Q e m u l s f:rename_formula f(body Q e m u l s)=body Q(ren f e)(rn f m)(rn f u)(rn f l)(ren f s).
Proof. unfold body,ent,moved,scoped;cbn [rename_formula rename_term pars];rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren,ArithmeticFusedOccurrenceCopyTreeLive.good_ren,ArithmeticOffsetShiftProgram.fact_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma body_sub Q e m u l s f:subst_formula f(body Q e m u l s)=body Q(sub f e)(st f m)(st f u)(st f l)(sub f s).
Proof. unfold body,ent,moved,scoped;cbn [subst_formula subst_term pars];rewrite ArithmeticRankedRedexProgram.fact_subst,ArithmeticUniformSweepActions.rank_sub,ArithmeticFusedOccurrenceCopyTreeLive.good_sub,ArithmeticOffsetShiftProgram.fact_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma active_ext Q e z m u l(E:forall i,e i=z i):active Q e m u l=active Q z m u l.
Proof. unfold active;f_equal;[unfold rank,obs,ArithmeticRankedUniformObserver.size;repeat rewrite E;reflexivity|apply body_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]]. Qed.
Lemma active_ren Q e m u l f:rename_formula f(active Q e m u l)=active Q(ren f e)(rn f m)(rn f u)(rn f l).
Proof. unfold active;rewrite block_rename,body_ren,ArithmeticUniformStampObservers.rank_ren,!up_rename;f_equal;apply body_ext;[intro i;apply up_rename|intros i B;unfold ren;cbn [rename_term];rewrite ArithmeticClauseRenaming.lift_many_before by exact B;reflexivity]. Qed.
Lemma active_sub Q e m u l f:subst_formula f(active Q e m u l)=active Q(sub f e)(st f m)(st f u)(st f l).
Proof. unfold active;rewrite ArithmeticGroundHornSyntax.block_subst,body_sub,ArithmeticUniformSweepActions.rank_sub,!lifted_up;f_equal;apply body_ext;[intro i;apply lifted_up|intros i B;apply lifts_before;exact B]. Qed.
Definition motive Q:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ m t l _ _=>active Q e m t l)
 (fun e d n t l g h=>ltac:(apply exists_bounded;unfold body,ent,moved,scoped;repeat first[apply ArithmeticFusedOccurrenceCopyTreeLive.good_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_eq|apply bounded_le]))
 (fun e z d n t l g h E=>active_ext Q e z n t l E)(fun e d n t l g h f=>active_ren Q e n t l f)(fun e d n t l g h f=>active_sub Q e n t l f).
Theorem pack G Q e m u l s(H:derives G(body Q e m u l s)):derives G(active Q e m u l).
Proof.
 pose (phys:=and_left _ _ _ H);pose (limit:=fun i=>ArithmeticRankedCompactRows.field G(pars(obs e))(s 2)(s 0)(s 1)l(s 3)(s 4)i phys).
 assert (B:forall i,i<6->derives G(Le(s i)(rank(obs e)))).
 { intros i b;destruct i as [|[|[|[|[|[|i]]]]]];try lia;first[exact(limit 1)|exact(limit 2)|exact(limit 0)|exact(limit 4)|exact(limit 5)|eapply transitive;[eapply and_left;do 3 eapply and_right;exact H|exact(limit 1)]]. }
 eapply (ArithmeticWitnessAssignments.witnesses G 6(rank(obs e))_ s B);rewrite body_sub,!assign_up,(body_ext Q _ e _ _ _ _ s);[exact H|intro i;apply assign_up|intros i b;apply assign_before;exact b].
Qed.
Definition open_active G Q e m u l X (H:derives G(active Q e m u l))
 (go:forall K f s,ext G K f->derives K(body Q(ren f e)(rn f m)(rn f u)(rn f l)s)->derives K(rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>6+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticFusedOccurrenceCopyShiftActive.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftActive.pack.

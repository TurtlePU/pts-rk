(** Bounded evidence that a particular term and stamp occur in the
    observer's original rank table. The depth stays explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticWitnessAssignments
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedObservedNode.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition atom0 p n t l d g h:=entry(pars p)d n t l g h.
Definition now p n t l:=ArithmeticBoundedQuantifierBlocks.exists_block 3(rank p)(atom0(ren(fun k=>3+k)p)(up 3 n)(up 3 t)(up 3 l)(Var 2)(Var 1)(Var 0)).
Lemma atom_ext p q n t l d g h(E:forall k,p k=q k):atom0 p n t l d g h=atom0 q n t l d g h.
Proof. unfold atom0,entry;cbn [pars];unfold rank;repeat rewrite E;reflexivity. Qed.
Lemma atom_ren p n t l d g h f:rename_formula f(atom0 p n t l d g h)=atom0(ren f p)(rn f n)(rn f t)(rn f l)(rn f d)(rn f g)(rn f h).
Proof. unfold atom0,entry;cbn [pars];rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma atom_sub p n t l d g h f:subst_formula f(atom0 p n t l d g h)=atom0(sub f p)(st f n)(st f t)(st f l)(st f d)(st f g)(st f h).
Proof. unfold atom0,entry;cbn [pars];rewrite ArithmeticRankedRedexProgram.fact_subst,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma now_ext p q n t l(E:forall k,p k=q k):now p n t l=now q n t l.
Proof. unfold now;assert(v:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite v;f_equal;apply atom_ext;intro k;unfold ren;rewrite E;reflexivity. Qed.
Lemma now_ren p n t l f:rename_formula f(now p n t l)=now(ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold now;rewrite block_rename,atom_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply atom_ext;intro k;apply up_rename. Qed.
Lemma now_sub p n t l f:subst_formula f(now p n t l)=now(sub f p)(st f n)(st f t)(st f l).
Proof. unfold now;rewrite block_subst,atom_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply atom_ext;intro k;apply lifted_up. Qed.
Lemma now_bounded p n t l:bounded(now p n t l).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticCheckerFacts.fact_bounded. Qed.
Definition at_entry G p d n t l g h (E:derives G(entry(pars p)d n t l g h)):derives G(now p n t l).
Proof.
 pose(s:=fun k=>nth k[h;g;d]Zero). pose(fld:=fun k=>ArithmeticRankedCompactRows.field G(pars p)d n t l g h k E).
 eapply(ArithmeticWitnessAssignments.witnesses G 3(rank p)_ s);[intros [|[|[|k]]] H;first[exact(fld 5)|exact(fld 4)|exact(fld 0)|lia]|].
 rewrite atom_sub,!assign_up,(atom_ext _ p _ _ _ _ _ _ (fun k=>assign_up 3 s(p k)));exact E.
Defined.
Definition open_node G p n t l X (E:derives G(now p n t l))
 (go:forall J f d g h,ext G J f->derives J(entry(pars(ren f p))d(rn f n)(rn f t)(rn f l)g h)->derives J(rename_formula f X)):derives G X.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3);[|exact E];unfold raise;eapply(go _ (fun k=>3+k)(Var 2)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End ArithmeticDevelopedObservedNode.
Print Assumptions ArithmeticDevelopedObservedNode.at_entry.

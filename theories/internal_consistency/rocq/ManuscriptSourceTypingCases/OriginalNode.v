(** Write an original inference whose children are physical source proofs.
    The guard may be synthesized in the destination table. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Bank Node.
From ManuscriptFormationGraph Require RuleGraph MeasuredRow MeasuredGraft CutClause.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationHeight Require Original Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation px:=Workspace.price.

Lemma copy G J f W R Q S (move:mv G J f)(src:derives G(raw W R))(dst:derives J(raw Q S))(grow:le J(rn f W)Q):
 forall ps js,MeasuredGraft.written G W R ps js->
 MeasuredGraft.written J Q S(map(rn f)ps)(map(rn f)js).
Proof.
 pose proof(move _ src)as M;rewrite model_rename in M.
 induction ps as [|p ps ih];intros [|j js] rows;try contradiction;[exact tt|].
 split;[|exact(ih js(snd rows))]. pose proof(move _ (fst rows))as head;rewrite fact_rename in head.
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow M dst head).
Qed.
Lemma member G W R :forall ps js,MeasuredGraft.written G W R ps js->
 forall i p,nth_error ps i=Some p->derives G(tree W R p(nth i js Zero)).
Proof.
 induction ps as [|x ps ih];intros [|j js] rows i p mem;try contradiction.
 - destruct i;discriminate.
 - destruct i;[injection mem as <-;exact(fst rows)|exact(ih js(snd rows)i p mem)].
Qed.
Theorem save G W R z out k a ps m c
 (src:derives G(raw W R))(inc:le G W z)(pay:le G(it 2442 z)out)
 (size:length ps=length(RuleGraph.kids k a))(rows:MeasuredGraft.written G W R ps(RuleGraph.kids k a))
 (cap:forall i p,nth_error ps i=Some p->le G p m)(within:le G(Succ m)c)(bound:le G c z)
 (fit:Workspace.small G a(Node.field z))
 (guard:forall J f,mv G J f->forall S,derives J(raw(Bank.width(rn f z))S)->
    derives J(RuleGraph.guard(Bank.width(rn f z))S k(act f a)))
 (tests:derives G(RuleGraph.tests k a)):
 derives G(Side.saved out(RuleGraph.label k a)c).
Proof.
 eapply(Bank.publish _ _ _ _ _ pay);intros J f mf S H dst dim.
 pose proof(mf _ src)as M;rewrite model_rename in M.
 pose(grow:=transitive _ _ _ _ (mf _ inc)(Node.low _ (rn f z))).
 pose(items:=copy G J f W R _ S mf src dst grow _ _ rows);rewrite CutClause.kids_ren in items.
 rewrite CutClause.label_ren.
 pose proof(mf _ tests)as t;unfold RuleGraph.tests in t;rewrite ArithmeticFormulaActions.rename_subst_formula in t.
 apply(Node.write _ (rn f z) _ _ k(act f a)(map(rn f)ps)(rn f m)(rn f c) dst dim).
 - intro i;pose proof(mf _ (fit i))as b;cbn [rename_formula]in b;unfold Node.field,Workspace.price in b;rewrite !ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - exact(guard J f mf S dst).
 - exact t.
 - rewrite <-CutClause.kids_ren,!length_map;exact size.
 - intros i v at0;rewrite nth_error_map in at0;destruct(nth_error ps i)as [p|]eqn:eqp;try discriminate;injection at0 as <-.
   eapply transitive;[exact(mf _ (Workspace.field _ _ _ _ _ 0(member G W R _ _ rows i p eqp)))|].
   eapply transitive;[exact(mf _ inc)|]. unfold Node.field,Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.increasing.
 - exact items.
 - intros i v at0;rewrite nth_error_map in at0;destruct(nth_error ps i)as [p|]eqn:eqp;try discriminate;injection at0 as <-.
   pose proof(mf _ (member G W R _ _ rows i p eqp))as row;rewrite fact_rename in row.
   exact(DepthView.put _ _ _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (mf _ (cap i p eqp)))
     (Original.from_tree _ _ _ _ _ _ _ M dim(ArithmeticTermTowerBounds.monotone 256 _ _ _ grow) row)).
 - exact(mf _ within).
 - exact(mf _ bound).
Qed.
Print Assumptions save.

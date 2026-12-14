(** Recover every literal child under one opening of the parent list. *)
From Stdlib Require Import List Lia.
From ManuscriptAnchoredApplication Require Endpoint.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptSignedAnchor Require Walk Entry.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallCongruence.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation pos e c:=(Entry.position(t e)c).
Record port G (e:env)c p j:Type:=Port {
 strict:derives G(Le(Succ p)c); located:derives G(pos e p);
 row:derives G(fact(e 1)(Succ(e 0))Tree[p;j]); task:derives G(Query.task e p j)
}.
Lemma open_list k G e c a cs Z (world:Fold.world G e)(ih:derives G(Walk.history e c))
 (parent:derives G(pos e c))(width:derives G(Le c(t e 20)))
 (root:derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))c))
 (ls:derives G(fact(e 1)(Succ(e 0))Children[cs;codes(RuleGraph.kids k a)]))
 (use:forall J f,mv G J f->forall ps,length ps=length(RuleGraph.kids k a)->
  derives J(Eq(RuleGraph.digit k(act f a)ps)(rn f c))->
  (forall i,i<length(RuleGraph.kids k a)->port J(act f e)(rn f c)(nth i ps Zero)(rn f(nth i(RuleGraph.kids k a)Zero)))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TagInductionChildren.open_list _ _ _ _ _ _ _ eq_refl (Fold.old _ _ world)ls).
 intros J f m ps len seq kids.
 pose proof(m _ root)as shape;cbn [rename_formula]in shape;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in shape.
 assert(full:derives J(Eq(RuleGraph.digit k(act f a)ps)(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact shape];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact seq]. }
 pose proof(m _ parent)as site;unfold Entry.position in site;rewrite PhysicalOccurrence.occurs_ren in site.
 pose proof(m _ ih)as past;rewrite ManuscriptAnchoredApplication.Endpoint.history_ren in past.
 apply(use J f m ps len full);intros i idx.
 pose(cut:=Principal.strict _ _ _ _ ps i full).
 pose(hit:=imp_elim _ _ _ (ManuscriptAnchoredApplication.Endpoint.child_position J(act f e)_ _ _ ps i ltac:(lia) site full)(m _ width)).
 exact(Port J(act f e)(rn f c)_ _ cut hit(kids i idx)(Walk.child J(act f e)(rn f c)_ _ past cut(kids i idx)hit)).
Qed.
Print Assumptions open_list.

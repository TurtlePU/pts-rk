(** Inspect the physical child list once. Each selected proof has the two
    relational rows at the same physical digit, and both descent measures. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTypedSourceApplicationRules
 ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Theorem open_list G W R V H c j r cs js h Z
 (raw:derives G(model W R(Succ W)))(depth:derives G(Depth.model V H))
 (shape:derives G(Eq(pair_term j(pair_term r cs))c))
 (ls:derives G(fact R(Succ W)Children[cs;codes js]))(measured:derives G(Depth.tree V H c h))
 (use:forall J f ps,mv G J f->length ps=length js->derives J(Eq(codes ps)(rn f cs))->
  (forall i,i<length js->let p:=nth i ps Zero in
    (derives J(fact(rn f R)(Succ(rn f W))Tree[p;rn f(nth i js Zero)])*
    (derives J(Le(Succ p)(rn f c))*derives J(DepthView.below(rn f V)(rn f H)p(rn f h))))%type)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TagInductionChildren.open_list (length js) _ _ _ _ js _ eq_refl raw ls).
 intros J f move ps len list_eq rows.
 pose proof(move _ shape)as outer;cbn[rename_formula]in outer;rewrite !ArithmeticCallSyntax.pair_rename in outer.
 assert(node:derives J(Eq(pair_term(rn f j)(pair_term(rn f r)(codes ps)))(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact outer].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact list_eq]. }
 pose proof(move _ measured)as mt;unfold Depth.tree in mt;rewrite DepthView.row_ren in mt.
 pose proof(move _ depth)as D;rewrite Depth.model_ren in D.
 pose(forest:=DepthView.forest_of_node _ _ _ _ _ _ _ D
    (two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ node)(eq_reflexivity _ _)mt)).
 apply(use _ _ ps move len list_eq);intros i idx;split;[exact(rows i idx)|]. split.
 - eapply right_equality;[exact node|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component|].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - eapply DepthView.child;[apply nth_error_nth';lia|exact D|exact forest].
Qed.
Theorem open_below G V H p b Z (lt:derives G(DepthView.below V H p b))
 (use:forall J f k,mv G J f->derives J(Le(Succ k)(rn f b))->derives J(Depth.tree(rn f V)(rn f H)(rn f p)k)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact lt|]. eapply(use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|
 eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here]. Qed.
Theorem below_mono G V H p b d (lt:derives G(DepthView.below V H p b))(le:derives G(Le b d)):
 derives G(DepthView.below V H p d).
Proof. eapply(open_below _ _ _ _ _ _ lt);intros J f k m h ht;rewrite DepthView.below_ren.
 exact(DepthView.put _ _ _ _ _ k(transitive _ _ _ _ h(m _ le))ht). Qed.
Print Assumptions open_list.

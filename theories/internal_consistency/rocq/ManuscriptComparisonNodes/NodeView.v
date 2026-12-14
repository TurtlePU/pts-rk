(** A single physical source Tree determines one of the six original
    typing clauses. Its judgment, rule parameters and child list all
    belong to that same code. *)
From Stdlib Require Import List.
From ManuscriptComparisonNodes Require ClauseView.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require SubjectTags TagInductionChildren.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules
 ArithmeticSourceTreeInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticDomainSyntax ArithmeticTreeCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Definition node k a cs := pair_term(ClauseView.judgment_of k a)(pair_term(ClauseView.key k a)cs).

Theorem from_tree G W R p d C s T Z (old:derives G(model W R(Succ W)))
 (tree:derives G(fact R(Succ W)Tree[p;tj d C s T]))
 (use:forall k J f a cs, mv G J f ->
  (forall i,i<ArithmeticClauseFormula.local_count(ClauseView.clause k)->derives J(Le(a i)(rn f W))) ->
  derives J(Eq(node k a cs)(rn f p)) ->
  derives J(Eq(ClauseView.judgment_of k a)(tj(rn f d)(rn f C)(rn f s)(rn f T))) ->
  derives J(fact(rn f R)(Succ(rn f W))Children[cs;codes(ClauseView.subjudgments k a)]) ->
  derives J(ClauseView.tests k a) ->
  derives J(FormationSites.premises(rn f W)(rn f R)(ClauseView.clause k)a) ->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticTypedSourceTreeViews.unpack_node G W R p _ old tree)].
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W F);
  pose(D:=here J F) end.
 pose(f:=fun i=>3+i). pose proof(m _ old)as raw;rewrite model_rename in raw.
 pose(shape:=and_left _ _ _ D). pose(parts:=and_right _ _ _ D).
 pose proof(and_left _ _ _ parts)as rule. pose(list0:=and_right _ _ _ parts).
 unfold ArithmeticClauseFormula.up in rule;rewrite ArithmeticTypedSourceTreeViews.tj_rename in rule.
 unshelve eapply(ClauseView.from_rule _ (rn f W)(rn f R)(rn f d)(rn f C)(rn f s)(rn f T)
   (Var 2)(Var 0)_ _ raw rule).
 intros k K g a move bounds hd judgment body tests premises.
 pose(u:=fun i=>g(f i)). assert(push:mv G K u).
 { intros A v;unfold u;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ v)). }
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(move _ list0)as L;rewrite fact_rename in L;cbn[map]in L.
 pose proof(move _ shape)as outer;cbn[rename_formula]in outer;rewrite !ArithmeticCallSyntax.pair_rename in outer.
 change (derives K(Eq(pair_term(rn g(rn f(tj d C s T)))(pair_term(rn g(Var 2))(rn g(Var 1))))(rn g(rn f p))))in outer.
 rewrite !ArithmeticEquality.rename_term_comp,ArithmeticTypedSourceTreeViews.tj_rename in outer.
 repeat rewrite ArithmeticEquality.rename_term_comp in judgment.
 apply(use k K u a (rn g(Var 1)) push).
 - intro i;intros B;pose proof(bounds i B)as b;rewrite ArithmeticEquality.rename_term_comp in b;exact b.
 - eapply ArithmeticEquality.transitivity;[|exact outer];apply ArithmeticCallCongruence.pair_equal;[exact judgment|].
   apply ArithmeticCallCongruence.pair_equal;[exact hd|apply eq_reflexivity].
 - exact judgment.
 - change(derives K(fact(rn g(rn f R))(Succ(rn g(rn f W)))Children[rn g(Var 1);rn g(Var 0)]))in L.
   repeat rewrite ArithmeticEquality.rename_term_comp in L.
   exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ body)L).
 - exact tests.
 - repeat rewrite ArithmeticEquality.rename_term_comp in premises;exact premises.
Qed.

Theorem open_children G W R k a cs Z (old:derives G(model W R(Succ W)))
 (forest:derives G(fact R(Succ W)Children[cs;codes(ClauseView.subjudgments k a)]))
 (use:forall J f ps, mv G J f -> length ps=length(ClauseView.subjudgments k a) ->
  derives J(Eq(codes ps)(rn f cs)) ->
  (forall i, i<length(ClauseView.subjudgments k a) ->
    derives J(fact(rn f R)(Succ(rn f W))Tree[nth i ps Zero;rn f(nth i(ClauseView.subjudgments k a)Zero)])) ->
  derives J(rename_formula f Z)):derives G Z.
Proof. eapply TagInductionChildren.open_list;[reflexivity|exact old|exact forest|].
 intros J f m ps count eq reads;exact(use J f ps m count eq reads). Qed.
Print Assumptions from_tree.
Print Assumptions open_children.

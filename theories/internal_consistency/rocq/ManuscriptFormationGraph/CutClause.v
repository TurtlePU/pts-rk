(** Primitive clause dispatch for the measured cut. It keeps both the actual
    subgoal labels and the original source children, including equalities. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticTypedSourceTreeViews ArithmeticClauseArguments
 ArithmeticHornCases ArithmeticSourceModelWitnesses ArithmeticGroundHornSyntax ArithmeticCheckerInversion ArithmeticCheckerRules
 ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Lemma kids_ren k a f:map(rn f)(RuleGraph.kids k a)=RuleGraph.kids k(act f a).
Proof. unfold RuleGraph.kids;rewrite map_map;apply map_ext;intro;apply ArithmeticDigitSubstitution.rename_subst_term. Qed.
Lemma key_ren k a f:rn f(RuleGraph.key k a)=RuleGraph.key k(act f a).
Proof. apply ArithmeticDigitSubstitution.rename_subst_term. Qed.
Lemma label_ren k a f:rn f(RuleGraph.label k a)=RuleGraph.label k(act f a).
Proof. apply ArithmeticDigitSubstitution.rename_subst_term. Qed.
Lemma check_rule G W R r j js Z (raw:derives G(model W R(Succ W)))(row:derives G(rr W R Rule[r;j;js]))
 (use:forall k J f a,mv G J f->derives J(Eq(RuleGraph.key k a)(rn f r))->derives J(Eq(RuleGraph.label k a)(rn f j))->
 derives J(Eq(codes(RuleGraph.kids k a))(rn f js))->derives J(RuleGraph.guard(rn f W)(rn f R)k a)->
 derives J(RuleGraph.tests k a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticHornCases.checker;[|exact raw|exact(and_left _ _ _ row)|exact(and_right _ _ _ row)].
 assert(one:forall k,ArithmeticHornCases.branch(RuleGraph.cl k)G W R(Succ W)(invoke Rule[r;j;js])Z).
 { intro k;unfold ArithmeticHornCases.branch.
   set(n:=ArithmeticClauseFormula.local_count(RuleGraph.cl k)).
   pose(M:=here(ArithmeticBoundedQuantifierBlocks.context n W G)(ArithmeticGroundHornSyntax.matrix(RuleGraph.cl k)R(Succ W)(invoke Rule[r;j;js]))).
   pose(S:=RuleGraph.shape k).
   eapply(use k _ _ Var (ArithmeticSourceModelWitnesses.under_block n G _ _)).
   - unfold RuleGraph.key;rewrite ArithmeticEquality.subst_term_identity;exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 0(head_agreement S)M).
   - unfold RuleGraph.label;rewrite ArithmeticEquality.subst_term_identity;exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 1(head_agreement S)M).
   - unfold RuleGraph.kids;rewrite (map_ext (subst_term Var) id) by apply ArithmeticEquality.subst_term_identity;rewrite map_id;
     exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 2(head_agreement S)M).
   - unfold RuleGraph.guard;rewrite (map_ext (subst_term Var) id) by apply ArithmeticEquality.subst_term_identity;rewrite map_id;exact(and_right _ _ _(and_right _ _ _ M)).
   - unfold RuleGraph.tests;rewrite ArithmeticFormulaSubstitution.subst_formula_identity;exact(and_left _ _ _(and_right _ _ _ M)). }
 change(ArithmeticHornCases.branches ArithmeticCheckerRules.rules G W R(Succ W)(invoke Rule[r;j;js])Z).
 cbn[ArithmeticCheckerRules.rules ArithmeticHornCases.branches].
 split;[exact(one RuleGraph.empty)|].
 split;[exact(one RuleGraph.extend)|].
 split;[exact(one RuleGraph.sort)|].
 split;[exact(one RuleGraph.variable)|].
 split;[exact(one RuleGraph.product)|].
 split;[exact(one RuleGraph.abstraction)|].
 split;[exact(one RuleGraph.application)|].
 split;[exact(one RuleGraph.conversion)|].
 split;[exact(one RuleGraph.reflexivity_rule)|].
 split;[exact(one RuleGraph.symmetry)|].
 split;[exact(one RuleGraph.transitivity_rule)|].
 split;[exact(one RuleGraph.beta)|].
 split;[exact(one RuleGraph.product_eq)|].
 split;[exact(one RuleGraph.lambda_eq)|].
 split;[exact(one RuleGraph.application_eq)|].
 split;[exact(one RuleGraph.conversion_eq)|].
 exact tt.
Qed.
Theorem tree G W R c j Z (raw:derives G(model W R(Succ W)))(src:derives G(rr W R Tree[c;j]))
 (use:forall k J f a cs,mv G J f->
 derives J(Eq(RuleGraph.label k a)(rn f j))->
 derives J(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))(rn f c))->
 derives J(rr(rn f W)(rn f R)Children[cs;codes(RuleGraph.kids k a)])->
 derives J(RuleGraph.guard(rn f W)(rn f R)k a)->derives J(RuleGraph.tests k a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticTypedSourceTreeViews.unpack_node _ _ _ _ _ raw src)].
 match goal with |-derives (?T::?K) _=>pose(P:=here K T);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W T)end.
 pose proof(m _ raw)as M;rewrite model_rename in M.
 pose(rule:=and_left _ _ _(and_right _ _ _ P)).
 eapply(check_rule _ _ _ _ _ _ _ M rule);intros k J f a move rk lab goals guards tests.
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 set(l:=fun i=>f(3+i)).
 pose proof(move _ (and_left _ _ _ P))as outer;cbn[rename_formula]in outer;rewrite !ArithmeticCallSyntax.pair_rename in outer.
 unfold ArithmeticClauseFormula.up in outer,lab;repeat rewrite ArithmeticEquality.rename_term_comp in outer;repeat rewrite ArithmeticEquality.rename_term_comp in lab.
 repeat rewrite ArithmeticEquality.rename_term_comp in guards.
 apply(use k J l a (rn f(Var 1)));[intros F d;unfold l;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply move,m,d|exact lab| | |exact guards|exact tests].
 - eapply ArithmeticEquality.transitivity;[|exact outer];apply ArithmeticCallCongruence.pair_equal;[exact lab|apply ArithmeticCallCongruence.pair_equal;[exact rk|apply eq_reflexivity]].
 - pose proof(move _ (and_right _ _ _(and_right _ _ _ P)))as ch;rewrite fact_rename in ch;cbn[map]in ch;unfold ArithmeticClauseFormula.up in ch;
   cbn[rename_term]in ch;repeat rewrite ArithmeticEquality.rename_term_comp in ch.
   eapply two_equal;[apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact goals|exact ch].
Qed.
Print Assumptions tree.

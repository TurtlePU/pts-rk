(** Expose the original operand and the measured family selected by the
    operator's regularity induction hypothesis. The cut price is paid by
    the application code, even when the chosen family proof exceeds it. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredRow Children ProductRows ProductGeneration.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticSourceModelWitnesses ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
From ManuscriptFullCutOperator Require Witness Generation.
From ManuscriptFormationGraph Require Application CutCodomain RuleGraph.
From ManuscriptFundedEntrance Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticCheckerRules ArithmeticNaturalFunctionality.
Local Abbreviation env_for:=ManuscriptFormationGraph.Application.env_for.
From ManuscriptFullCutOperator Require Rows.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptFormationGraph Require CutClause CutWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallArguments.
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.

From ManuscriptFullCutOperator Require Raw Endpoint.
From ManuscriptFormationOperator Require Application.
Local Abbreviation key:=ManuscriptFormationOperator.Application.code.
Local Abbreviation product_data W R V H a p w:=
 (ProductRows.data(ManuscriptFormationGraph.Application.env_for W R V H(a 0)(a 1)(a 4)(a 5)p)w).

Record data G W0 R0 W R V H a p q w h : Type:=Data {
 guard:derives G(RuleGraph.guard W0 R0 RuleGraph.application a);
 operator:derives G(rr W0 R0 Tree[p;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]);
 operand:derives G(rr W0 R0 Tree[q;tj(a 0)(a 1)(a 7)(a 4)]);
 cut:derives G(rr W0 R0 Substitute[Zero;a 7;a 5;a 8]);
 forms:derives G(product_data W R V H a p w);
 product:derives G(RuleGraph.guard W R RuleGraph.product(ManuscriptFullCutOperator.Rows.registers a w));
 measured:derives G(Depth.tree V H(w 7)h);
 shorter:derives G(Le(Succ h)p);
 below:derives G(Le h p);
 paid:derives G(Le(CutCodomain.root_cost q h)(key a p q))
}.
Arguments guard {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments operator {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments operand {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments cut {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments forms {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments product {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments measured {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments shorter {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments below {_ _ _ _ _ _ _ _ _ _ _ _} _.
Arguments paid {_ _ _ _ _ _ _ _ _ _ _ _} _.

Definition read G W0 R0 W R V H a p q Z:=forall J f n w h,mv G J f->
 data J(rn f W0)(rn f R0)(rn f W)(rn f R)(rn f V)(rn f H)(Raw.decoded(act f a)n)(rn f p)(rn f q)w h->
 derives J(rename_formula f Z).

Lemma at_pack G W R V H a p g Z
 (M:derives G(model W R(Succ W)))(D:derives G(Depth.model V H))
 (form:derives G(MeasuredRow.pack W R V H(tj(a 0)(a 1)(pi(a 4)(a 5))(U g))p))
 (use:forall J f w h,mv G J f->derives J(Witness.data(act f(ManuscriptFormationGraph.Application.env_for W R V H(a 0)(a 1)(a 4)(a 5)p))w)->
 derives J(Depth.tree(rn f V)(rn f H)(w 7)h)->derives J(Le(Succ h)(rn f p))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(parts:=ManuscriptFullCutOperator.Rows.family _ _ _ _ _ _ _ _ _ _ _ M D form).
 eapply(Witness.take _ _ _ parts);intros J f w move full;pose(orig:=and_left _ _ _ full).
 assert(b:derives J(DepthView.below(rn f V)(rn f H)(w 7)(rn f p))).
 { unfold ProductRows.data in orig;cbn [ArithmeticClauseInvariant.formulas]in orig;do 7 apply and_right in orig;exact(and_left _ _ _ orig). }
 eapply(Children.open_below _ _ _ _ _ _ b);intros I l h mv1 less ht.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I (fun i=>l(f i))(act l w)h).
 - intros A proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mv1 _ (move _ proof)).
 - pose proof(mv1 _ full)as facts;rewrite Witness.data_ren,ManuscriptFullCutOperator.Endpoint.data_comp in facts;exact facts.
 - repeat rewrite ArithmeticEquality.rename_term_comp in ht;exact ht.
 - rewrite ArithmeticEquality.rename_term_comp in less;exact less.
Qed.

Theorem from_tree G W0 R0 W R V H a p q g Z
 (old:derives G(model W0 R0(Succ W0)))(raw:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (app:derives G(rr W0 R0 Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (formation:derives G(MeasuredRow.pack W R V H(tj(a 0)(a 1)(pi(a 4)(a 5))(U g))p))
 (use:read G W0 R0 W R V H a p q Z):derives G Z.
Proof.
 pose(kids:=Raw.children _ _ _ _ _ _ old app).
 pose(edge:=AppView.from_tree G W0 R0(a 0)(a 1)(a 4)(a 5)(a 6)(a 7)(a 8)(codes[p;q])old app).
 eapply(Raw.inspect _ _ _ _ _ _ _ old app);intros J f n move gd.
 pose proof(move _ formation)as formed;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in formed.
 pose proof(move _ raw)as M;rewrite model_rename in M. pose proof(move _ height)as D;rewrite Depth.model_ren in D.
 eapply(at_pack J _ _ _ _ (act f a)(rn f p)(rn f g)_ M D formed).
 intros I l w h mv1 full ht less;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(tr:=fun i=>l(f i)).
 assert(m:mv G I tr)by(intros A proof;unfold tr;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mv1 _ (move _ proof))).
 apply(use I tr(rn l n)w h m).
 pose proof(mv1 _ gd)as gd';unfold RuleGraph.guard in gd';rewrite CutWalk.values_ren in gd'.
 assert(grd:derives I(RuleGraph.guard(rn tr W0)(rn tr R0)RuleGraph.application(Raw.decoded(act tr a)(rn l n)))).
 { unfold RuleGraph.guard;change(derives I(RuleGraph.guard(rn l(rn f W0))(rn l(rn f R0))RuleGraph.application(act l(Raw.decoded(act f a)n))))in gd'.
   assert(ex:forall i,act l(Raw.decoded(act f a)n)i=Raw.decoded(act tr a)(rn l n)i).
   { intros [|[|[|i]]];cbn [act Raw.decoded];unfold act,tr;first[reflexivity|apply ArithmeticEquality.rename_term_comp]. }
   unfold RuleGraph.guard in gd'|-*;repeat rewrite ArithmeticEquality.rename_term_comp in gd';fold tr in gd'.
   replace (map (subst_term (Raw.decoded(act tr a)(rn l n))) (ArithmeticHornProofs.premises(RuleGraph.cl RuleGraph.application)))
     with (map (subst_term (act l(Raw.decoded(act f a)n))) (ArithmeticHornProofs.premises(RuleGraph.cl RuleGraph.application))).
   - exact gd'.
   - apply map_ext;intro term0;apply ArithmeticEquality.subst_term_ext,ex. }
 pose proof(m _ (and_left _ _ _ kids))as op;pose proof(m _ (and_right _ _ _ kids))as arg.
 rewrite fact_rename in op,arg;cbn [map]in op,arg;rewrite ArithmeticTypedSourceTreeViews.tj_rename in op,arg;rewrite ArithmeticBinaryConstructors.binary_rename in op.
 pose proof(m _ (and_right _ _ _ edge))as sub;rewrite fact_rename in sub.
 change(derives I(Witness.data(ManuscriptFormationGraph.Application.env_for (rn l(rn f W))(rn l(rn f R))(rn l(rn f V))(rn l(rn f H))
 (rn l(rn f(a 0)))(rn l(rn f(a 1)))(rn l(rn f(a 4)))(rn l(rn f(a 5)))(rn l(rn f p)))w))in full.
 repeat rewrite ArithmeticEquality.rename_term_comp in full;repeat rewrite ArithmeticEquality.rename_term_comp in ht;repeat rewrite ArithmeticEquality.rename_term_comp in less.
 pose(bp:=ArithmeticCallBounds.forget_successor _ _ _ less).
 constructor;first[exact grd|exact op|exact arg|exact sub|exact(and_left _ _ _ full)|exact ht|exact less|exact bp|
 exact(ManuscriptFullCutOperator.Rows.product_guard I (rn tr W)(rn tr R)(rn tr V)(rn tr H)(Raw.decoded(act tr a)(rn l n))(fun _=>rn tr p)w full)|idtac].
 eapply transitive;[apply CutCodomain.fee|].
 eapply(Recurrence.two _ _ _ [rn tr p;rn tr q] 1 0 _ _ _ _ eq_refl eq_refl);[apply reflexive|exact bp].
Qed.
Definition at_original:=from_tree.
Print Assumptions from_tree.

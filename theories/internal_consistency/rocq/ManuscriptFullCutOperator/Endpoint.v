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

Definition read G W R V H c T (a t:env) Z :=
 forall J f w h,mv G J f ->
 Rows.data J (rn f W)(rn f R)(rn f V)(rn f H)(rn f c)(rn f T)(act f a)(act f t)w h ->
 derives J(rename_formula f Z).

Lemma data_comp e w f l:Witness.data(act l(act f e))w=Witness.data(act(fun i=>l(f i))e)w.
Proof. unfold Witness.data;rewrite Application.data_comp. unfold Witness.rest,act;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.

Theorem at_rows G W R V H c T a t g Z
 (raw:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (physical:derives G(Eq(RuleGraph.digit RuleGraph.application a[t 7;t 8])c))
 (operator:derives G(rr W R Tree[t 7;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]))
 (operand:derives G(rr W R Tree[t 8;tj(a 0)(a 1)(a 7)(a 4)]))
 (sub:derives G(rr W R Substitute[Zero;a 7;a 5;T]))
 (formation:derives G(MeasuredRow.pack W R V H(tj(a 0)(a 1)(pi(a 4)(a 5))(U g))(t 7)))
 (use:read G W R V H c T a t Z):derives G Z.
Proof.
 pose(parts:=Rows.family _ _ _ _ _ _ _ _ _ _ _ raw height formation).
 eapply(Witness.take G (Rows.frame W R V H a t) Z parts);intros J f w move full.
 pose(orig:=and_left _ _ _ full).
 assert(below:derives J(DepthView.below(rn f V)(rn f H)(w 7)(rn f(t 7)))).
 { unfold ProductRows.data in orig;cbn [ArithmeticClauseInvariant.formulas]in orig;do 7 apply and_right in orig;exact(and_left _ _ _ orig). }
 eapply(Children.open_below _ _ _ _ _ _ below);intros I k h mv1 less ht.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(tr:=fun i=>k(f i)).
 assert(m:mv G I tr)by(intros X proof;unfold tr;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mv1 _ (move _ proof))).
 apply(use I tr(act k w)h m).
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ operator)as op;pose proof(m _ operand)as arg;rewrite fact_rename in op,arg;cbn[map]in op,arg;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in op,arg;rewrite ArithmeticBinaryConstructors.binary_rename in op.
 pose proof(m _ sub)as cut;rewrite fact_rename in cut.
 pose proof(mv1 _ full)as bundle;rewrite Witness.data_ren,data_comp in bundle.
 repeat rewrite ArithmeticEquality.rename_term_comp in ht. repeat rewrite ArithmeticEquality.rename_term_comp in less.
 pose proof(m _ physical)as head.
 change(derives I(Eq(rn tr(pair_term (RuleGraph.label RuleGraph.application a)
  (pair_term(RuleGraph.key RuleGraph.application a)(codes[t 7;t 8]))))(rn tr c)))in head.
 cbn[rename_formula]in head;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren,ArithmeticTypedSourceApplicationRules.codes_rename in head.
 exact(Rows.write _ _ _ _ _ _ _ _ _ _ _ gd op arg cut bundle ht less head).
Qed.

Theorem at_site G e tags c d C s T x l a t W R V H g Z
 (node:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t)
 (old:derives G(model(e 0)(e 1)(Succ(e 0))))(raw:derives G(model W R(Succ W)))
 (height:derives G(Depth.model V H))(inc:derives G(Le(e 0)W))
 (formation:derives G(MeasuredRow.pack W R V H(tj(a 0)(a 1)(pi(a 4)(a 5))(U g))(t 7)))
 (use:read G W R V H c T a t Z):derives G Z.
Proof.
 pose(operator:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc old raw(SelectedNode.children node 0 ltac:(cbn;lia))).
 pose(operand:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc old raw(SelectedNode.children node 1 ltac:(cbn;lia))).
 clearbody operator operand.
 change(derives G(rr W R Tree[t 7;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]))in operator.
 change(derives G(rr W R Tree[t 8;tj(a 0)(a 1)(a 7)(a 4)]))in operand.
 pose(guard:=Carriers.guards _ _ _ _ _ RuleGraph.application a old raw inc(SelectedNode.premises node)).
 pose(facts:=ApplicationPair.inspect _ _ _ a(SelectedNode.premises node)).
 pose(s0:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ facts)))).
 pose(eqT:=snd(snd(snd(CaseContext.fields node)))).
 pose(sub:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc old raw
  (ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
  (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)eqT s0)).
 exact(at_rows G W R V H c T a t g Z raw height guard (SelectedNode.raw_root node) operator operand sub formation use).

Qed.

Theorem from_formation G e tags c d C s T x l a t W1 R1 V1 H1 W R V H g cf hf Z
 (node:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t)
 (old:derives G(model(e 0)(e 1)(Succ(e 0))))(src:derives G(model W1 R1(Succ W1)))(meas:derives G(Depth.model V1 H1))
 (common:derives G(model W R(Succ W)))(height:derives G(Depth.model V H))
 (old_room:derives G(Le(e 0)W))(raw_room:derives G(Le W1 W))(ht_room:derives G(Le V1 V))
 (original:derives G(rr W1 R1 Tree[cf;tj(a 0)(a 1)(pi(a 4)(a 5))(U g)]))
 (depth:derives G(Depth.tree V1 H1 cf hf))(paid:derives G(Le hf(t 7)))
 (use:read G W R V H c T a t Z):derives G Z.
Proof.
 refine(at_site G e tags c d C s T x l a t W R V H g Z node old common height old_room _ use).
 exact(Carriers.pack _ _ _ _ _ _ _ _ _ _ _ src common meas height raw_room ht_room
 (MeasuredRow.put _ _ _ _ _ _ _ _ _ original depth paid)).
Qed.
Print Assumptions at_site.
Print Assumptions from_formation.

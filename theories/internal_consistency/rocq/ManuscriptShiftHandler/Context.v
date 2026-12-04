From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticTypedSourceTreeViews ArithmeticOffsetShiftProgram.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause CutWalk.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptShiftNodes Require Node Endpoint.
From ManuscriptShiftInduction Require Emit.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftHandler Require Slots.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation op_of:=TaggedReplay.instruction.
Local Abbreviation raw e i j:=(ArithmeticCheckerFacts.model(e i)(e j)(Succ(e i))).
Record facts G e op a b ps qs:Type:=Facts {
 old_size:length ps=kids op;new_size:length qs=kids op;
 tables:derives G(Models.models e);source:derives G(raw e 1 2);target:derives G(raw e 5 6);
 includes:derives G(Le(e 1)(e 5));guard:derives G(RuleGraph.guard(e 1)(e 2)(op_of op)a);
 kept:Endpoint.retained G op a b;children:Slots.all_rows G e op a b ps qs
}.
Arguments old_size {_ _ _ _ _ _ _} _.
Arguments new_size {_ _ _ _ _ _ _} _.
Arguments tables {_ _ _ _ _ _ _} _.
Arguments source {_ _ _ _ _ _ _} _.
Arguments target {_ _ _ _ _ _ _} _.
Arguments includes {_ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _} _.
Arguments kept {_ _ _ _ _ _ _} _.
Arguments children {_ _ _ _ _ _ _} _.
Lemma ranks_move G J f op a b (m:mv G J f)(r:Endpoint.retained G op a b):
 Endpoint.retained J op(act f a)(act f b).
Proof. destruct op;try exact tt;exact(m _(fst r),m _(snd r)). Qed.
Lemma move G J f e op a b ps qs (m:mv G J f)(base:facts G e op a b ps qs):
 facts J(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs).
Proof.
 destruct base as [oa ob model0 raw0 raw1 incl old ranks rows];constructor.
 - now rewrite length_map.
 - now rewrite length_map.
 - rewrite <-Models.applied in model0|-*;pose proof(m _ model0)as h;rewrite ArithmeticFormulaActions.rename_subst_formula in h;exact h.
 - pose proof(m _ raw0)as h;rewrite model_rename in h;exact h.
 - pose proof(m _ raw1)as h;rewrite model_rename in h;exact h.
 - exact(m _ incl).
 - pose proof(m _ old)as h;unfold RuleGraph.guard in *;rewrite CutWalk.values_ren in h;exact h.
 - exact(ranks_move _ _ _ _ _ _ m ranks).
 - exact(Slots.move _ _ _ _ _ _ _ _ _ m rows).
Qed.
Definition inputs e op a b ps qs w:=Schema.inputs e(Node.key op a ps)(RuleGraph.label(op_of op)a)
 (Node.key op b qs)(RuleGraph.label(op_of op)b)w.
Lemma input_ren e op a b ps qs w f:rename_formula f(inputs e op a b ps qs w)=
 inputs(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs)(act f w).
Proof.
 unfold inputs,Schema.inputs,Schema.tag,Schema.edge,SubjectTags.row,Node.key;
 cbn [rename_formula];rewrite !fact_rename,ArithmeticOffsetShiftProgram.fact_rename;
 cbn [rename_term map];rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!Emit.digit_ren,!CutClause.label_ren,!TagPackets.ceiling_ren;reflexivity.
Qed.

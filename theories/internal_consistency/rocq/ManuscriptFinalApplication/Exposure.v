(** Open the physical product data inside the formation phase, before the
    two typing recursion steps spend the later typing-phase digits. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalApplication Require Parts Donor AtSite.
From ManuscriptWholePair Require Schema Walk Request Children.
From ManuscriptFullCutCaller Require Caller.
From ManuscriptFullCutFunding Require Child Price Hardware Prior.
From ManuscriptFullCutOperator Require Witness Rows.
From ManuscriptFundedBoard Require Board.
From ManuscriptMeasuredBinder Require Bank.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationGraph Require RuleGraph ProductRows CutClause MeasuredGraft GraftBudget Application.
From ManuscriptFormationOperator Require Reserve Application.
From ManuscriptHeightEquality Require Resources.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFinalChild Require Select.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tr:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=SubjectTags.application_case.
Definition use G e a b Z:=forall J f,mv G J f->forall w,Parts.data J(act f e)(act f a)(act f b)w->derives J(rename_formula f Z).

Lemma at_prior G e a b W Z (world:Schema.world G e)
 (space:le G(Bank.width W)(tr e 0))(clock:le G(Succ(b 7))W)(span:le G(Succ(b 7))(tr e 8))
 (prior:derives G(Reserve.typed W(a 0)(a 1)(pi(a 4)(a 5))(b 7)))(go:use G e a b Z):derives G Z.
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 assert(hi:le G(Workspace.price(tr e 0))(tr e 18))by(do 7 eapply and_right;exact entry).
 eapply(Prior.from_operator G W _ _ _ _ _ Z prior);intros J f m R V H rank raw dim paid formed.
 pose(view:=ManuscriptFullCutOperator.Rows.family _ _ _ _ _ _ _ _ _ _ _ raw dim formed).
 eapply(Witness.take _ _ _ view);intros I g w mg rows;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 set(fg:=fun i=>g(f i)). pose(both:=Select.compose _ _ _ _ _ m mg).
 apply(go I fg both w).
 pose proof(mg _ raw)as src;rewrite model_rename in src.
 pose proof(mg _ dim)as ht;rewrite Depth.model_ren in ht.
 pose proof(both _ space)as bill;cbn[rename_formula]in bill;rewrite Bank.width_ren in bill.
 assert(wfit:le G W(tr e 18)).
 { eapply transitive;[apply ArithmeticTermTowerBounds.increasing with(k:=1024)|].
   eapply transitive;[exact space|]. eapply transitive;[apply ArithmeticTermTowerBounds.increasing with(k:=256)|exact hi]. }
 apply(Parts.from_witness I(act fg e)(act fg a)(act fg b)w(rn fg W)(rn g R)(rn g V)(rn g H)(Schema.move _ _ _ _ both world)).
 - cbn [rename_term] in src;rewrite !ArithmeticEquality.rename_term_comp in src;exact src.
 - exact ht.
 - exact bill.
 - pose proof(mg _ paid)as ip;cbn[rename_formula]in ip;rewrite ArithmeticEquality.rename_term_comp in ip.
   exact(transitive _ _ _ _ ip(both _ wfit)).
 - exact(both _ clock).
 - exact(both _ span).
 - unfold Witness.data,Witness.rest,ProductRows.data,ManuscriptFullCutOperator.Rows.frame,ManuscriptFormationGraph.Application.env_for,act in rows|-*.
   cbn [nth] in rows|-*;rewrite !ArithmeticEquality.rename_term_comp in rows;exact rows.
Qed.
Section Live.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(tr e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Let source:=and_left _ _ _ asked.
Let tree:=and_left _ _ _ source.
Let occ:=and_left _ _ _(and_right _ _ _ source).
Let node:=AtSite.large world site.
Let parent:=Caller.physical node tree.
Let location:=Caller.location node occ.
Let entry:=Agreement.entry _ _ _ world.
Theorem from_node Z(go:use G e a b Z):derives G Z.
Proof.
 pose proof(SelectedNode.children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site 0 ltac:(cbn;lia))as fn.
 pose(less:=and_right _ _ _(Children.at_slot G(tr e 20)(tr e 8)c app b 0 ltac:(cbn;lia)
   (SelectedNode.root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)(occ,Payment.within _ _ _ _ _ 0 tree))).
 pose(root:=and_left _ _ _(and_right _ _ _(and_left _ _ _ entry))).
 pose(span:=transitive _ _ _ _ less(PhysicalOccurrence.below_root _ _ _ _ (Payment.within _ _ _ _ _ 0(and_right _ _ _ root))
  (Payment.within _ _ _ _ _ 0 tree)occ)).
 eapply(Child.from_occurrence _ _ _ _ _ _ entry parent location).
 intros J f m bp hi bl lo W z data.
 pose(world':=Schema.move _ _ _ _ m world). pose(ent:=Agreement.entry _ _ _ world').
 pose proof(m _ parent)as approw;rewrite fact_rename in approw;cbn [map]in approw;
   unfold ManuscriptFullCutFunding.Price.key in approw;rewrite ManuscriptFormationOperator.Application.code_ren,CutClause.label_ren in approw.
 pose proof(m _ location)as hit;rewrite PhysicalOccurrence.occurs_ren in hit;unfold ManuscriptFullCutFunding.Price.key in hit;rewrite ManuscriptFormationOperator.Application.code_ren in hit.
 change(derives G(fact(tr e 21)(Succ(tr e 20))Tree[b 7;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]))in fn.
 pose proof(m _ fn)as op;rewrite fact_rename in op;cbn [map]in op;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in op.
 pose(after_list:=and_right _ _ _(and_right _ _ _ data)).
 pose(gap:=and_left _ _ _ after_list). pose(limit:=and_left _ _ _(and_right _ _ _ after_list)).
 pose(digits:=and_right _ _ _(and_right _ _ _ after_list)).
 pose(low:=and_left _ _ _ digits). pose(high:=and_right _ _ _ digits).
 pose(physical:=Hardware.at_application J(tr(act f e))(act f a)(rn f(b 7))(rn f(b 8))lo hi W z ent approw hit gap limit low high).
 pose proof(and_left _ _ _(and_right _ _ _ data))as lb.
 unfold SourceLengths.binary_row in lb;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in lb.
 pose(before:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _ gap)))limit).
 pose(saved:=Donor.from_list J(tr(act f e))W(rn f(b 7))(rn f(b 8)) _ _ _ _ bl lo ent(and_left _ _ _ physical)op lb before low).
 pose(board:=and_left _ _ _(and_right _ _ _(and_right _ _ _ physical))).
 assert(bank:le J(Bank.width W)(rn f(tr e 0))).
 { eapply transitive;[|exact board]. unfold Board.Q. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   apply ArithmeticTermTowerBounds.increasing with(k:=1024). }
 pose(clock:=transitive _ _ _ _ (m _ (transitive _ _ _ _ less(Payment.within _ _ _ _ _ 0 tree)))(and_left _ _ _ physical)).
 eapply(at_prior J(act f e)(act f a)(act f b)W _ world' bank clock(m _ span)saved).
 intros I g mg w parts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go I _ (Select.compose _ _ _ _ _ m mg)w).
 destruct parts as [ch lw nr pr me rk mx nu ne sp];constructor;try (intros k; specialize(ch k);specialize(lw k);specialize(nr k)).
 all:unfold Parts.code,RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node,RuleGraph.label,RuleGraph.key,ManuscriptFullCutOperator.Rows.registers,
   Parts.ctx,Parts.depth,Parts.body,Schema.trace,act in ch,lw,nr,pr,me,rk,mx,nu,ne,sp|-*;cbn [RuleGraph.shape subst_term nth] in pr,me|-*;
   repeat match goal with H: _ |- _ => progress rewrite !ArithmeticEquality.rename_term_comp in H end;
   try assumption.
Qed.
End Live.
Print Assumptions from_node.

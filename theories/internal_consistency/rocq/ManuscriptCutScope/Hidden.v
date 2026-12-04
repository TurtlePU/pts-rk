(** Pay for the scope of the exact shifted operand, then synthesize the
    actual dependent product in a second compact original model. *)
From Stdlib Require Import List.
From ManuscriptCutScope Require Board Banks Rows Tip.
From ManuscriptCutTip Require Scoped.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppHidden CutAppGuards RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation
 ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Lemma price_ren W f:rn f(Board.price W)=Board.price(rn f W).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Definition consumer G beta W b a k z n Z:=forall J f,mv G J f->forall S T A B l,
 Rows.result J beta(rn f W)(rn f b)(mapped(rn f)a)(rn f k)(rn f z)(rn f n)S T A B l->derives J(rename_formula f Z).

Theorem from_numbers G beta e w a tape seed base n Z
 (geo:derives G(CutFrames.geometry e))(src:derives G(raw(e 1)(e 2)))(dst:derives G(raw(e 5)(e 6)))
 (fee:derives G(Le(Board.price(e 1))(e 7)))(word:derives G(Le(CutSpine.word e)(e 5)))
 (root_num:derives G(row(e 1)(e 2)Natural[e 12;base]))(root_scope:derives G(row(e 1)(e 2)Scope[base;e 16]))
 (trace:derives G(CutFrames.traces true e w tape seed))
 (old:derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a))
 (depth:derives G(Eq(a 2)(Succ n)))(kn:derives G(Le(w 5)n))(at_tip:derives G(row(e 5)(e 6)Natural[w 2;n]))
 (use:consumer G beta(e 1)(e 7)a(w 5)(w 4)n Z):derives G Z.
Proof.
 pose(orig:=Board.original_number _ _ _ _ _ old).
 pose(ns:=left_equality _ _ _ _ depth(Workspace.field _ _ _ _ _ 1 orig)).
 pose(steps:=transitive _ _ _ _ kn (ArithmeticCallBounds.forget_successor _ _ _ ns)).
 eapply(Banks.allocate G(e 1));intros J f m R S T sm cs pt.
 pose proof(m _ geo)as geom;rewrite Tip.geometry_ren in geom.
 pose proof(m _ src)as om;rewrite model_rename in om.
 pose proof(m _ dst)as dm;rewrite model_rename in dm.
 pose proof(m _ fee)as reserve;cbn [rename_formula]in reserve;rewrite price_ren in reserve.
 pose proof(m _ word)as wide;cbn [rename_formula]in wide;unfold CutSpine.word,Workspace.price in wide;rewrite ArithmeticTermTowerBounds.iterate_rename in wide.
 pose proof(m _ root_num)as num;rewrite fact_rename in num.
 pose proof(m _ root_scope)as scoped;rewrite fact_rename in scoped.
 pose proof(m _ trace)as tr;rewrite Tip.trace_ren in tr.
 pose proof(m _ at_tip)as tip;rewrite fact_rename in tip.
 pose proof(m _ old)as guards;rewrite Tip.guard_ren in guards.
 pose(ac:=Tip.account J(mapped(rn f)e)(mapped(rn f)w)(rn f tape)(rn f seed)(rn f base)(rn f n)R
   geom om dm sm reserve wide num scoped tr (m _ steps)tip).
 pose(operand:=ArithmeticModelCarrier.original_fact J _ _ _ _ Scope _ (ArithmeticAdditionCancellation.extend_right _ _ _)sm cs(and_right _ _ _(and_right _ _ _ ac))).
 pose(copied:=Board.guards_copy _ _ _ _ _ _ _ om cs(Board.old_room _ _)guards).
 destruct(CutAppHidden.scopes _ _ _ _ _ guards)as [dom fam].
 pose(pc:=Board.query J(rn f(e 1))(Succ(rn f n))(rn f(a 4))(rn f(a 5))(m _ ns)
  (Workspace.field _ _ _ _ _ 1 dom)(Workspace.field _ _ _ _ _ 1 fam)).
 eapply(CutAppHidden.product J beta(mapped(rn f)a)(Board.width(rn f(e 1)))S(Board.output(rn f(e 1)))T
 (rn f n)(rn f(w 5))(rn f(w 4))_ copied cs pt pc(reflexive _ _)(m _ depth)(m _ kn)operand).
 intros K g A B l v _ _ lift domain family whole;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(move:=Banks.compose _ _ _ _ _ m v).
 pose proof(v _ cs)as cc;pose proof(v _ pt)as pp;rewrite model_rename in cc,pp;cbn[rename_term]in cc,pp;
 rewrite Board.width_ren,ArithmeticEquality.rename_term_comp in cc;
 rewrite Board.output_ren,ArithmeticEquality.rename_term_comp in pp.
 apply(use K _ move(rn g S)(rn g T)A B l);constructor;[exact cc|exact pp| | |exact(move _ depth)|exact(move _ kn)| | | | |].
 - eapply transitive;[exact(fst(Board.prices _ _))|].
   pose proof(move _ fee)as fe;cbn [rename_formula]in fe;rewrite price_ren in fe;exact fe.
 - pose proof(move _ src)as oo;rewrite model_rename in oo;pose proof(move _ old)as gr;rewrite Tip.guard_ren in gr.
   exact(Board.guards_copy _ _ _ _ _ _ _ oo cc(Board.old_room _ _)gr).
 - clearbody operand;change(derives J(row(Board.width(rn f(e 1)))S Scope[rn f n;rn f(w 4)]))in operand.
   pose proof(v _ operand)as sc;rewrite fact_rename in sc;cbn [map rename_term]in sc;
   rewrite Board.width_ren,!ArithmeticEquality.rename_term_comp in sc;exact sc.
 - rewrite Board.output_ren,!ArithmeticEquality.rename_term_comp in lift;exact lift.
 - unfold mapped in domain;cbv beta in domain;rewrite Board.output_ren,!ArithmeticEquality.rename_term_comp in domain;exact domain.
 - unfold mapped in family;cbv beta in family;rewrite Board.output_ren,!ArithmeticEquality.rename_term_comp in family;exact family.
 - unfold mapped in whole;cbv beta in whole;rewrite Board.output_ren,!ArithmeticEquality.rename_term_comp in whole;exact whole.
Qed.
Print Assumptions from_numbers.

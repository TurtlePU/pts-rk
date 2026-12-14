From Stdlib Require Import List.
From ManuscriptMeasuredBinder Require Bank Select.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition chosen W R H j cap c h:=And(row W R Tree[c;j])(And(Depth.tree W H c h)(Le h cap)).
Lemma moved W R H j cap c h f:rename_formula f(chosen W R H j cap c h)=
 chosen(rn f W)(rn f R)(rn f H)(rn f j)(rn f cap)(rn f c)(rn f h).
Proof. unfold chosen,Depth.tree,Depth.row;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma one G W R H j cap Z (p:derives G(MeasuredRow.pack W R W H j cap))
 (use:forall J f,mv G J f->forall c h,derives J(chosen(rn f W)(rn f R)(rn f H)(rn f j)(rn f cap)c h)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(MeasuredRow.take _ _ _ _ _ _ _ _ p);intros J f c h m tree dep bound.
 exact(use J f m c h(and_intro _ _ _ tree(and_intro _ _ _ dep bound))).
Qed.
Definition three W R H j k l cap body cj hj ck hk cl hl:=And(chosen W R H j cap cj hj)
 (And(chosen W R H k cap ck hk)(chosen W R H l body cl hl)).
Theorem at_packs G W R H j k l cap body Z
 (a:derives G(MeasuredRow.pack W R W H j cap))(b:derives G(MeasuredRow.pack W R W H k cap))
 (c:derives G(MeasuredRow.pack W R W H l body))
 (use:forall J f,mv G J f->forall cj hj ck hk cl hl,
  derives J(three(rn f W)(rn f R)(rn f H)(rn f j)(rn f k)(rn f l)(rn f cap)(rn f body)cj hj ck hk cl hl)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(one _ _ _ _ _ _ _ a);intros I f m cj hj first.
 pose proof(m _ b)as p;rewrite MeasuredRow.ren in p.
 eapply(one _ _ _ _ _ _ _ p);intros J g v ck hk second.
 pose(fg:=Select.join _ _ _ _ _ m v).
 pose proof(fg _ c)as q;rewrite MeasuredRow.ren in q.
 eapply(one _ _ _ _ _ _ _ q);intros K u t cl hl last.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(t _ (v _ first))as p1;rewrite !moved in p1.
 pose proof(t _ second)as p2;rewrite moved in p2.
 repeat rewrite ArithmeticEquality.rename_term_comp in p1.
 repeat rewrite ArithmeticEquality.rename_term_comp in p2.
 repeat rewrite ArithmeticEquality.rename_term_comp in last.
 apply(use K _ (Select.join _ _ _ _ _ fg t)(rn u(rn g cj))(rn u(rn g hj))(rn u ck)(rn u hk)cl hl).
 unfold three;rewrite !ArithmeticEquality.rename_term_comp;exact(and_intro _ _ _ p1(and_intro _ _ _ p2 last)).
Qed.
Theorem select G lo W R H j k l cap body Z (src:derives G(model W R(Succ W)))(md:derives G(Depth.model W H))
 (room:le G lo W)(a:derives G(Side.saved lo j cap))(b:derives G(Side.saved lo k cap))(c:derives G(Side.saved lo l body))
 (use:forall J f,mv G J f->forall cj hj ck hk cl hl,
  derives J(three(rn f W)(rn f R)(rn f H)(rn f j)(rn f k)(rn f l)(rn f cap)(rn f body)cj hj ck hk cl hl)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(open1:=fun j c (s:derives G(Side.saved lo j c))=>Bank.common G W R H j c src md(Side.grow _ _ _ _ _ _ room(reflexive _ _)s)).
 exact(at_packs _ _ _ _ _ _ _ _ _ _ (open1 _ _ a)(open1 _ _ b)(open1 _ _ c)use).
Qed.
Print Assumptions at_packs.
Print Assumptions select.

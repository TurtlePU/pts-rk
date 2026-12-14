(** A rule handler receives the genuine signed premises in one input
    digit, regardless of the sizes of the proofs that supplied them. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require Resources Measured AtHeight Publish Written.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows StagePrices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction ArithmeticInductionSyntax
 ArithmeticDomainSyntax ArithmeticEquality ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules
 ArithmeticTermTowerBounds ArithmeticFiniteChoiceConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation bill:= (ArithmeticTermTowerBounds.iterate StagePrices.storage).

Definition premises G J e f js z:=forall i d D x y A n,nth_error js i=Some(ej d D x y A)->
 derives G(fact(e 1)(Succ(e 0))Natural[d;n])->
 derives J(OccurrenceRows.packet(act f e)z(rn f n)(rn f x)(rn f y)).
Lemma normalized G e f g h z (slot:AtHeight.slot G(act g(act f e))h z):
 AtHeight.slot G(act(fun i=>g(f i))e)h z.
Proof.
 destruct slot as [env rank paid w p s];constructor.
 - rewrite <-Resources.data_ren,<-ArithmeticDomainSyntax.rename_formula_comp,!Resources.data_ren;exact env.
 - unfold act in rank;rewrite ArithmeticEquality.rename_term_comp in rank;exact rank.
 - unfold AtHeight.at_before,act in paid|-*;repeat rewrite ArithmeticEquality.rename_term_comp in paid;exact paid.
 - unfold act in w;rewrite ArithmeticEquality.rename_term_comp in w;exact w.
 - unfold act in p;rewrite ArithmeticEquality.rename_term_comp in p;exact p.
 - unfold act in s;rewrite ArithmeticEquality.rename_term_comp in s;exact s.
Qed.
Theorem run G e c d D x y A r cs j js n (env:derives G(Resources.data e))
 (root:derives G(Eq(pair_term(ej d D x y A)(pair_term r cs))c))
 (ls:derives G(fact(e 1)(Succ(e 0))Children[cs;codes(j::js)]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (past:derives G(ArithmeticInductionSyntax.before(property Measured.invariant e)c))
 (local:forall J f h z,mv G J f->AtHeight.slot J(act f e)h z->premises G J e f(j::js)z->
   derives J(OccurrenceRows.packet(act f e)(bill z)(rn f n)(rn f x)(rn f y))):
 derives G(Measured.all_heights e c(ej d D x y A)).
Proof.
 apply Measured.publish;intros I f h m cap height. rewrite ArithmeticTypedSourceApplicationRules.ej_rename.
 pose proof(m _ env)as F;rewrite Resources.data_ren in F.
 pose proof(m _ root)as eqp;cbn[rename_formula]in eqp;rewrite !ArithmeticCallSyntax.pair_rename in eqp.
 pose proof(m _ ls)as rows;rewrite fact_rename in rows;cbn[map]in rows;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in rows.
 pose proof(m _ num)as nd;rewrite fact_rename in nd.
 pose(pos:=Written.positive I _ _ _ _ (rn f c) _ _ (rn f cs)(rn f j)(map(rn f)js)h
   (Resources.original _ _ F)(Resources.depth _ _ F)eqp height rows).
 apply(Publish.stage I(act f e)h _ _ _ _ _ (rn f n) F nd pos).
 intros J g z move slot. pose(k:=fun i=>g(f i)).
 assert(combined:mv G J k)by(intros B pr;unfold k;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ pr))).
 pose(here_slot:=normalized _ _ _ _ _ _ slot).
 pose proof(combined _ root)as now_root;cbn[rename_formula]in now_root;rewrite !ArithmeticCallSyntax.pair_rename in now_root.
 pose proof(combined _ ls)as now_rows;rewrite fact_rename in now_rows;cbn[map]in now_rows;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in now_rows.
 pose proof(combined _ past)as hist;rewrite ArithmeticInductionSyntax.before_rename,property_rename in hist.
 pose proof(move _ height)as depth;unfold Depth.tree in depth;rewrite DepthView.row_ren in depth.
 unfold act in depth;repeat rewrite ArithmeticEquality.rename_term_comp in depth.
 assert(ask:premises G J e k(j::js)z).
 { intros i d' D' x' y' T n' member natural.
   pose proof(combined _ natural)as nn;rewrite fact_rename in nn.
   eapply(Written.child J(act k e)(rn k c) _ _ _ (map(rn k)(j::js)) i _ _ _ _ _ _ (rn g h) z).
   - rewrite nth_error_map,member;cbn[option_map];rewrite ArithmeticTypedSourceApplicationRules.ej_rename;reflexivity.
   - exact here_slot.
   - exact now_root.
   - exact now_rows.
   - exact depth.
   - exact nn.
   - exact hist. }
 pose(out:=local J k (rn g h)z combined here_slot ask).
 rewrite !ArithmeticEquality.rename_term_comp.
 eapply ArithmeticFiniteChoiceConstruction.same_formula;[exact out|];apply Occurrence.packet_ext.
 intro i;unfold k,Occurrence.sites,act;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Print Assumptions run.

(** Present one local signed constructor at every usable digit of the
    source tower. Its hypothesis can inspect both the height and the row. *)
From Stdlib Require Import List.
From ManuscriptHeightEquality Require Resources AtHeight.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows PriorOccurrence PhysicalPremise StagePrices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticFiniteChoiceConstruction
 ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticEquality ArithmeticFormulaSubstitution
 ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation bill:= (ArithmeticTermTowerBounds.iterate StagePrices.storage).

Lemma normalize G e f g h v (s:AtHeight.slot G(act g(act f e))(rn g(rn f h))v):
 AtHeight.slot G(act(fun i=>g(f i))e)(rn(fun i=>g(f i))h)v.
Proof.
 destruct s as [env rank digit w p t];constructor.
 - rewrite <-Resources.data_ren,<-ArithmeticDomainSyntax.rename_formula_comp,!Resources.data_ren;exact env.
 - unfold act in rank|-*;repeat rewrite ArithmeticEquality.rename_term_comp in rank;exact rank.
 - unfold AtHeight.at_before,act in digit|-*;repeat rewrite ArithmeticEquality.rename_term_comp in digit;exact digit.
 - unfold act in w|-*;rewrite ArithmeticEquality.rename_term_comp in w;exact w.
 - unfold act in p|-*;rewrite ArithmeticEquality.rename_term_comp in p;exact p.
 - unfold act in t|-*;rewrite ArithmeticEquality.rename_term_comp in t;exact t.
Qed.

Theorem stage G e h d D x y A n (F:derives G(Resources.data e))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))(positive:derives G(Le(Succ Zero)h))
 (local:forall J f v,mv G J f->AtHeight.slot J(act f e)(rn f h)v->
   derives J(OccurrenceRows.packet(act f e)(bill v)(rn f n)(rn f x)(rn f y))):
 derives G(Occurrence.task e h(ej d D x y A)).
Proof.
 apply(OccurrenceRows.publish _ _ _ _ _ _ _ _ _ (Resources.original _ _ F)num).
 intros I f z m rank end_digit. pose proof(m _ F)as env;rewrite Resources.data_ren in env.
 eapply(AtHeight.open_stage I(act f e)(rn f h)z _ env rank (m _ positive) end_digit).
 intros J g v move slot paid. rewrite PhysicalPremise.packet_ren.
 eapply PriorOccurrence.widen;[|exact paid].
 pose(k:=fun i=>g(f i)).
 assert(combined:mv G J k)by(intros a p;unfold k;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ p))).
 pose(out:=local J k v combined(normalize _ _ _ _ _ _ slot)).
 rewrite !ArithmeticEquality.rename_term_comp.
 eapply ArithmeticFiniteChoiceConstruction.same_formula;[exact out|];apply Occurrence.packet_ext.
 intro i;unfold k,Occurrence.sites,act;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Print Assumptions stage.

(** From a literal original equality subtree to a paid six-rule signed
    family. The remaining local argument constructs the erased beta step. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OriginalCases SourceAmbient SourceSeed PriorOccurrence OccurrenceRows.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction
 ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions ArithmeticTypedSourceApplicationRules ArithmeticBoundedDigits
 ArithmeticDomainSyntax ArithmeticBoundedDigitSubstitution ArithmeticFiniteChoiceConstruction ArithmeticFormulaSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.

Theorem at_digit (beta:OriginalCases.beta) G e c d D x y A n z
 (ctx:derives G(SourceAmbient.data e)) (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;ej d D x y A]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n])) (below:derives G(Le c(e 8)))
 (small:derives G(Le z(e 12))) (mark:derives G(digit(e 14)(e 13)(position e c)z)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 pose (raw:=and_left _ _ _ (and_left _ _ _ ctx)).
 assert (ambient:ArithmeticSourceTreeInduction.assumptions G SourceAmbient.assumptions e)
 by (unfold ArithmeticSourceTreeInduction.assumptions;rewrite SourceAmbient.apply_data;exact ctx).
 pose proof(ArithmeticSourceTreeInduction.tree _ schema _ e c _ Occurrence.small (OriginalCases.cases beta) ambient raw tree)as result.
 rewrite Occurrence.at_occurrence in result.
 exact(OccurrenceRows.read _ _ _ _ _ _ _ _ _ _ result tree num below small mark).
Qed.

Theorem from_frame (beta:OriginalCases.beta) G e c d D x y A n Z
 (F:derives G(PriorOccurrence.frame e)) (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;ej d D x y A]))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n])) (below:derives G(Le c(e 8)))
 (use:forall J f Tag R H v z, mv G J f ->
  let p:=SourceSeed.params (act f e) Tag R H v in
  derives J(SourceAmbient.data p) -> derives J(Le z(p 12)) ->
  derives J(digit(p 14)(p 13)(position p (rn f c))z) ->
  derives J(OccurrenceRows.packet p z (rn f n)(rn f x)(rn f y))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(sg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 pose(last:=PriorOccurrence.inside G e _ F (ArithmeticSuccessorDeductions.successor_monotone _ _ _ below)).
 eapply(ArithmeticSourceModelWitnesses.with_digit G _ _ _ _ (position e c));[exact sg|exact last|].
 intros I f z m small mark. unfold position in mark;rewrite PriorOccurrence.pos_ren in mark.
 pose proof(m _ F)as frame;rewrite PriorOccurrence.frame_ren in frame.
 eapply(SourceSeed.allocate I (act f e) _ frame);intros J g Tag R H v u ctx.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(u _ (m _ tree))as tr;pose proof(u _ (m _ num))as depth.
 rewrite ArithmeticDomainSyntax.rename_formula_comp,fact_rename in tr,depth.
 cbn [map] in tr; rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tr.
 pose proof(u _ mark)as sz;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,PriorOccurrence.pos_ren in sz.
 cbn [rename_term] in sz;rewrite !ArithmeticEquality.rename_term_comp in sz.
 pose proof(u _ small)as cap;cbn [rename_formula] in cap;rewrite ArithmeticEquality.rename_term_comp in cap.
 pose proof(u _ (m _ below))as child;rewrite ArithmeticDomainSyntax.rename_formula_comp in child.
 set (h:=fun i=>g(f i)).
 pose (env:=SourceSeed.params (act h e) Tag R H v).
 assert (state:derives J(SourceAmbient.data env)).
 { eapply ArithmeticFiniteChoiceConstruction.same_formula;[exact ctx|].
   rewrite <-!SourceAmbient.apply_data. apply ArithmeticFormulaSubstitution.subst_formula_ext.
   intro i;unfold env,h,SourceSeed.params,act;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. }
 apply (use J h Tag R H v (rn g z) (Supply.join _ _ _ _ _ m u) state cap sz).
 exact (at_digit beta J env _ _ _ _ _ _ _ _ state tr depth child cap sz).
Qed.
Print Assumptions at_digit.
Print Assumptions from_frame.

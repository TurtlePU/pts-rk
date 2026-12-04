(** Compare signed source proofs at the physical equality key. This phase
    follows the formation receiver and precedes every typing digit. Both
    children of a transitivity node may use its single predecessor digit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From ManuscriptPassSize Require SourceSlots SourcePhases PhaseDigit.
From ManuscriptFinalChild Require Stage.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptWholePair Require Request.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticSourceWindowBudget ArithmeticSuccessorDeductions ArithmeticWorkerBodyEnvironment.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Definition mark(t:env)p z:=dg(t 14)(t 13)(Conversion.index t p)z.
Lemma mark_ren t p z f:rename_formula f(mark t p z)=mark(act f t)(rn f p)(rn f z).
Proof. unfold mark;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Conversion.index_ren;reflexivity. Qed.
Lemma fits G(t:env)p(entry:derives G(TraceEntry.entry t))(cap:le G p(t 8)):
 le G(Conversion.index t p)(t 11).
Proof. exact(PhaseDigit.comparison_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (and_left _ _ _ entry)(transitive _ _ _ _ cap(ArithmeticAdditionCancellation.extend_right _ _ _))). Qed.
Lemma positive G(t:env)p k z (small:k<=2^14)(entry:derives G(TraceEntry.entry t))
 (cap:le G p(t 8))(at_p:derives G(mark t p z)):le G(it k(t 0))z.
Proof.
 pose(F:=and_left _ _ _ entry). pose(sg:=Resources.tower _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(base:=SourcePhases.compare_base(t 15)(t 10)(t 8)).
 assert(ordered:le G(Formation.stop t)(SourcePhases.typing base Zero)).
 { eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]. apply ArithmeticAdditionCancellation.extend_right. }
 eapply ArithmeticSourceWindowBudget.repeated;[exact sg| |exact(fits _ _ _ entry cap)|
  exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))|exact at_p].
 eapply transitive;[apply Stage.advance_le,ordered|].
 eapply transitive;[apply PhaseDigit.distance,small|].
 apply PhaseDigit.ordered,ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.
Theorem child G(t:env)p s k z Z (small:k<=2^14)(entry:derives G(TraceEntry.entry t))
 (cap:le G p(t 8))(strict:le G(Succ s)p)(at_p:derives G(mark t p z))
 (use:forall J f,mv G J f->forall y,derives J(mark(act f t)(rn f s)y)->
  le J(it k(rn f(t 0)))y->le J(it k y)(rn f z)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(sg:=Resources.tower _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(sc:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ strict)cap).
 eapply(ArithmeticSourceModelWitnesses.with_digit G _ _ _ _ (Conversion.index t s));[exact sg|exact(fits _ _ _ entry sc)|].
 intros J f y m _ selected;rewrite Conversion.index_ren in selected.
 pose proof(m _ entry)as go;rewrite TraceEntry.entry_ren in go.
 pose proof(m _ at_p)as parent;rewrite mark_ren in parent.
 apply(use J f m y selected(positive _ _ _ _ _ small go(m _ sc)selected)).
 eapply(PhaseDigit.reserve _ _ _ _ _ _ _ _ _ _ k small).
 - exact(Resources.tower _ _ (and_left _ _ _(and_right _ _ _ go))).
 - apply ArithmeticSuccessorDeductions.successor_monotone;exact(m _ strict).
 - exact(fits _ _ _ go(m _ cap)).
 - exact selected.
 - exact parent.
Qed.
Theorem before_typing G(t:env)p q k z Z (small:k<=2^14)(entry:derives G(TraceEntry.entry t))
 (cap:le G p(t 8))(qcap:le G q(t 8))(typed:derives G(Request.stage t q z))
 (use:forall J f,mv G J f->forall y,derives J(mark(act f t)(rn f p)y)->
  le J(it k y)(rn f z)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(F:=and_left _ _ _ entry). pose(sg:=Resources.tower _ _ (and_left _ _ _(and_right _ _ _ entry))).
 eapply(ArithmeticSourceModelWitnesses.with_digit G _ _ _ _ (Conversion.index t p));[exact sg|exact(fits _ _ _ entry cap)|].
 intros J f y m _ selected;rewrite Conversion.index_ren in selected.
 pose proof(m _ F)as frm;rewrite ManuscriptUntaggedEquality.PriorOccurrence.frame_ren in frm.
 pose proof(m _ sg)as tower;rewrite ArithmeticTowerRowSyntax.segment_rename in tower.
 pose proof(m _ typed)as dest;rewrite Stage.stage_ren in dest.
 pose(t':=act f t). pose(a:=Stage.base t').
 assert(early:le J(Conversion.index t'(rn f p))(SourcePhases.typing a Zero)).
 { eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   apply PhaseDigit.ordered,ArithmeticSuccessorDeductions.successor_monotone.
   exact(transitive _ _ _ _ (m _ cap)(ArithmeticAdditionCancellation.extend_right _ _ _)). }
 apply(use J f m y selected).
 eapply ArithmeticSourceWindowBudget.repeated;[exact tower| | |exact selected|exact dest].
 - eapply transitive;[apply Stage.advance_le,early|]. eapply transitive;[apply PhaseDigit.distance,small|].
   apply PhaseDigit.ordered,ArithmeticSuccessorDeductions.successor_monotone,zero.
 - apply(PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frm),ArithmeticSuccessorDeductions.successor_monotone.
   exact(m _ qcap).
Qed.
Print Assumptions child.
Print Assumptions before_typing.

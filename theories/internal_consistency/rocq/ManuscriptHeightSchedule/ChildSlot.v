(** Open a physical child on either side of a comparison and pay for a
    complete local construction between its digit and the parent's digit. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassSize Require SourceSlots SourcePhases PhaseDigit.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticTermTowerBounds
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticBoundedDigits ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation segment:=ArithmeticTowerSyntax.segment.
Local Abbreviation slot:=SourcePhases.typing.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition rank (left:bool) h other:=Succ(if left then Add h other else Add other h).
Lemma strict G left k h other (smaller:derives G(Le(Succ k)h)):
 derives G(Le(Succ(rank left k other))(rank left h other)).
Proof.
 apply ArithmeticSuccessorDeductions.successor_monotone;destruct left;cbn.
 - exact(left_equality _ _ _ _ (ArithmeticSuccessorDeductions.left_successor G k other)
    (ArithmeticAdditionOrder.left_monotone _ _ _ other smaller)).
 - exact(left_equality _ _ _ _ (arithmetic G _ (addition_successor other k))
    (ArithmeticAdditionOrder.right_monotone _ _ _ other smaller)).
Qed.
Lemma rank_ren left h other f:rn f(rank left h other)=rank left(rn f h)(rn f other).
Proof. destruct left;reflexivity. Qed.
Lemma slot_ren base i f:rn f(slot base i)=slot(rn f base)(rn f i).
Proof. unfold slot,SourceSlots.block;cbn[rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.

Theorem funded G left V H p h other height M b T base y fee Z (small:fee<=2^14)
 (below:derives G(DepthView.below V H p h))
 (sg:derives G(segment height M b T))(last:derives G(Le(slot base(rank left h other))height))
 (parent:derives G(digit T b(slot base(rank left h other))y))
 (use:forall J f k z,mv G J f -> derives J(Le(Succ k)(rn f h)) ->
  derives J(Depth.tree(rn f V)(rn f H)(rn f p)k) ->
  derives J(digit(rn f T)(rn f b)(slot(rn f base)(rank left k(rn f other)))z) ->
  derives J(Le(it fee z)(rn f y)) -> derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact below|].
 match goal with |-derives (?F::?C) _=>assert(m:mv G (F::C) S)by(intros A a;apply under,renaming,a);
   pose(lt:=and_left _ _ _ (and_right _ _ _ (here C F))) end.
 pose proof(m _ sg)as s;rewrite ArithmeticTowerRowSyntax.segment_rename in s.
 pose proof(m _ parent)as pd;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,slot_ren,rank_ren in pd.
 pose proof(m _ last)as last';cbn[rename_formula]in last';rewrite slot_ren,rank_ren in last'.
 pose(order:=strict _ left (Var 0)(rn S h)(rn S other)lt).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (slot(rn S base)(rank left(Var 0)(rn S other))) _ s).
 - eapply transitive;[apply PhaseDigit.ordered,ArithmeticCallBounds.forget_successor,order|exact last'].
 - intros J f z move _ selected. unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof(move _ pd)as pd';rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,slot_ren,rank_ren in pd'.
   rewrite slot_ren,rank_ren in selected.
   pose proof(move _ s)as sg';rewrite ArithmeticTowerRowSyntax.segment_rename in sg'.
   pose proof(move _ last')as fits;cbn[rename_formula]in fits;rewrite slot_ren,rank_ren in fits.
   pose proof(move _ order)as dec;cbn[rename_formula rename_term]in dec;rewrite !rank_ren in dec.
   pose proof(PhaseDigit.reserve _ _ _ _ _ _ _ _ _ _ fee small sg' dec fits selected pd')as paid.
   pose proof(move _ lt)as lt';cbn[rename_formula rename_term]in lt'.
   match type of lt with derives ?I _=>assert(old:derives I (Depth.tree(rn S V)(rn S H)(rn S p)(Var 0))) by (do 2 eapply and_right;apply here) end.
   pose proof(move _ old)as proof;unfold Depth.tree in proof;rewrite DepthView.row_ren in proof.
   change (derives J (Le(Succ(rn f(Var 0)))(rn f(rn S h)))) in lt'.
   repeat rewrite ArithmeticEquality.rename_term_comp in selected.
   repeat rewrite ArithmeticEquality.rename_term_comp in paid.
   repeat rewrite ArithmeticEquality.rename_term_comp in lt'.
   repeat rewrite ArithmeticEquality.rename_term_comp in proof.
   eapply (use J _ (rn f(Var 0)) z);[|exact lt'|exact proof|exact selected|exact paid].
   intros A a;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ a)).
Qed.
Print Assumptions funded.

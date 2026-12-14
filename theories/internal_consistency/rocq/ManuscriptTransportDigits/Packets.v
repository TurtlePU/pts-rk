(** Evaluate the complete source induction for each physical child at the
    index of its premise list, including its measured regularity packet. *)
From Stdlib Require Import List Lia.
From SourceInduction Require SourceLengths PacketSchedule.
From ManuscriptTransportDigits Require Digit.
From ManuscriptWholeStart Require Formation.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr t op xs:=(fact(t 21)(Succ(t 20))op xs).
Lemma slot G W R l (raw:derives G(model W R(Succ W))):forall ps i,i<length ps->
 derives G(Binary.packet W R l(codes ps))->derives G(Binary.packet W R l(nth i ps Zero)).
Proof.
 induction ps as [|p ps IH];intros [|i] valid bits;cbn in valid;try lia.
 - exact(and_left _ _ _(Binary.split _ _ _ _ p(codes ps)raw bits)).
 - exact(IH i ltac:(lia)(and_right _ _ _(Binary.split _ _ _ _ p(codes ps)raw bits))).
Qed.
Theorem at_slot G t ps b l lo i j (entry:derives G(TraceEntry.entry t))(ok:i<length ps)
 (listrow:derives G(rr t Binary[codes ps;b;l]))(digit:derives G(Digit.mark t l lo))(top:derives G(Le(Digit.pos t l)(t 11)))
 (tr:derives G(rr t Tree[nth i ps Zero;j])):
 derives G(PacketSchedule.packet Classifier.joint lo(nth i ps Zero)j).
Proof.
 pose(F:=and_left _ _ _ entry). pose(md:=and_left _ _ _ F).
 pose(ch:=slot G(t 20)(t 21)l md ps i ok(Binary.put _ _ _ l(codes ps)b l listrow(reflexive _ _))).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ch].
 match goal with |-derives (?T::?Ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(t 20)T);
 pose(bi:=and_left _ _ _(here Ctx T));pose(inside:=and_right _ _ _(here Ctx T))end.
 pose proof(m _ F)as frm;rewrite PriorOccurrence.frame_ren in frm.
 pose(fds:=and_right _ _ _(and_right _ _ _ frm)). pose(st:=and_right _ _ _ fds).
 pose proof(m _ tr)as tree;rewrite fact_rename in tree.
 pose proof(m _ digit)as at0;unfold Digit.mark,Digit.pos in at0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,SourceLengths.index_ren in at0.
 pose proof(m _ top)as hi;cbn[rename_formula]in hi;unfold Digit.pos in hi;rewrite SourceLengths.index_ren in hi.
 unfold ArithmeticQuantifierBlocks.raise;rewrite PacketSchedule.packet_ren.
 set(f:=fun i=>2+i).
 apply(ManuscriptWholeStart.Formation.source _ (fun i=>nth i[rn f(t 20);rn f(t 21);rn f(t 11);rn f(t 12);rn f(t 13);rn f(t 14);rn f(t 15);rn f(t 16)]Zero)
   _ _ (Var 1)(Var 0)(SourceLengths.index 814(rn f(t 15))(rn f l))(rn f lo)).
 - exact(and_left _ _ _ frm).
 - exact(and_intro _ _ _(and_left _ _ _ fds)(and_intro _ _ _(and_left _ _ _ st)(and_left _ _ _(and_right _ _ _ st)))).
 - exact tree.
 - exact bi.
 - apply SourceLengths.index_mono;exact inside.
 - exact hi.
 - exact at0.
Qed.
Print Assumptions at_slot.

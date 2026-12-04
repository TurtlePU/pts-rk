(** Pay the retained binder from the two parts of the reachable request.
    All semantic witnesses are read or constructed in the fixed models. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticPairSquaring.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptDeletionWalk Require Walk.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionReach Require Driver Request.
From ManuscriptReachAbstraction Require Step.
From ManuscriptCompactBinder Require Branch.
From ManuscriptReachOperand Require Guard Transfer.
From ManuscriptReachPrice Require Entry Guard Geometry Slot LambdaStep.
From ManuscriptReachBinder Require Endpoint.
From ManuscriptReachFunds Require Funding.
From ManuscriptReachInduction Require State.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Lemma access : Step.access State.formula (Six.setup (Geometry.frame Var)).
Proof.
 intros G p a w t Z ambient old data reached shape wire physical use.
 destruct(Six.resources G p _ ambient)as [[ready widths] frame].
 rewrite Geometry.frame_sub in frame.
 pose proof reached as parts; rewrite State.literal in parts.
 pose(allow:=Funding.from_state _ _ _ _ frame (and_right _ _ _ parts)).
 eapply(Endpoint.with_inputs G p a w t(p 30)Z old data allow physical).
 intros J f m y A site erasure shift.
 pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w);pose(tt:=act f t).
 pose(chosen:=classified tt A).
 pose(d:=fields[pp 12;pp 13;pp 14;pp 15;y;A;Slot.bill pp ww](fun _=>Zero)).
 pose(packet:=LambdaRule.move _ _ _ _ _ _ m data).
 pose proof(m _ frame)as geometry; rewrite Geometry.frame_ren in geometry.
 pose proof(m _ physical)as shifts;rewrite Branch.physical_ren in shifts.
 pose proof(Step.move_guard _ _ _ _ _ _ _ m reached) as both;rewrite State.literal in both.
 pose(cost:=and_right _ _ _ both).
 pose(old_width:=and_left _ _ _ geometry).
 pose(paid:=LambdaStep.fields J pp aa ww chosen packet old_width cost site shifts shift).
 pose(operand:=Transfer.body J pp aa ww chosen packet shifts (and_left _ _ _ both)).
 pose(price:=LambdaStep.at_body J pp aa ww chosen packet old_width cost site shifts shift).
 destruct(Slot.receivers J pp aa ww(Slot.from_frame J pp geometry)cost)as [[ur xr]lr].
 apply(use J f m d).
 - constructor;[exact site| | |exact erasure|exact shift|exact paid|exact ur|exact xr|exact lr].
   + exact(model_at(raw_banks _ pp (fst(fst(fst(fst packet)))))10 ltac:(cbn;tauto)).
   + exact(receiver _ pp 0 _ eq_refl (fst(fst(fst(fst packet))))).
 - intros I g l q key;rewrite State.literal;apply and_intro.
   + pose proof(l _ operand)as h;rewrite ManuscriptReachOperand.Guard.ren in h.
     change(derives I(ManuscriptReachOperand.Guard.at_wire(act g pp)(Succ(rn g(ww 1)))(rn g(tt 5)))).
     exact h.
   + exact(price I g l q key).
Qed.
Theorem deduct : Driver.branch State.formula (Walk.setup (Six.setup (Geometry.frame Var))) intro_lam.
Proof. exact(Step.deduct State.formula _ State.stable access). Qed.
Print Assumptions access.
Print Assumptions deduct.

(** Seed the fixed donor directly from a shortened operand typing in the
    compact source bank. Its raw oracle can have its own width. *)
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Services.
From ManuscriptCompactHit Require Prepared.
From ManuscriptErasureLifting Require Donor.
From ManuscriptDeletionInitial Require Initial.
From ManuscriptDeletionConversion Require OperandDonor.
From ManuscriptReachOperand Require Guard Root Concrete.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Theorem start G p next n D E q u A i Z (bank:Prepared.bank G p next)
 (operand:derives G(typed(p 0)(p 1)n D E q u A i))
 (use:forall J f,moves G J f->forall P K,let b:=Root.install(act f p)P K in
   Prepared.bank J b(rn f next)->derives J(Guard.at_wire b(rn f n)(rn f u))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(depth:=successor_right _ _ _(Workspace.field _ _ _ _ _ 0 operand)).
 eapply(Donor.aux G(OperandDonor.width p));intros J f mv P K dst recv.
 rewrite OperandDonor.width_ren in dst,recv.
 pose(b:=Concrete.move_bank _ _ _ _ _ mv bank).
 pose proof(mv _ operand)as row;unfold typed in row;rewrite fact_rename in row.
 pose(init:=Initial.from_typing J(act f p)_ _ _ _ P K _ _ _ _ _ _ _
 (model_at(raw_banks _ _ (Prepared.fixed _ _ _ b)) 0 ltac:(simpl;auto))
 (Prepared.old_six _ _ _ b)row(and_left _ _ _(Prepared.fees _ _ _ b))dst recv(mv _ depth)).
 apply(use J f mv P K(Root.installed_bank _ _ _ _ _ b)).
 exact(and_intro _ _ _ (and_intro _ _ _ dst recv)(and_intro _ _ _ (mv _ depth)init)).
Qed.
Print Assumptions start.

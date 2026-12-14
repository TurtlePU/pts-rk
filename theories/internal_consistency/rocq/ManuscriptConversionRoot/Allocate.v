(** Allocate the physical root bank, supply both independent starting heights,
    and publish the selected result at a common receiver. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachRoot Require Layout.
From ManuscriptPricedDeletion Require Ledger Rows.
From ManuscriptRetainedRoot Require Cuts Bank Fund Root.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptConversionPrice Require Reserve Startup.
From ManuscriptRetainedChain Require Reached.
From ManuscriptConversionWalk Require Cases Dispatch.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptRetainedGeneral Require Initial Readback.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition use G a d h Z:=Readback.use G a(Reserve.padded d h)h Z.

Section PhysicalRoot.
Variable converted:Dispatch.branch TypingProgram.conversion.

Local Lemma from_funded G p a d h Z (site:Fund.data G p a(Startup.price d h))
 (paid:Ledger.inputs G a d h)
 (out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 pose(pp:=Initial.params p Zero).
 pose(data:=Initial.root G p a Zero _ site).
 destruct(Startup.initialize G p a Zero d h site paid out)as [cost extra].
 pose(chosen:=Cases.induction converted G pp(Layout.coords a)(Layout.request p a)(Startup.payload d h)h d
  data cost extra (Initial.window G p(Fund.fixed _ _ _ _ site))).
 exact(Readback.publish G p a(Reserve.padded d h)h Z (Fund.receiver _ _ _ _ site)(Fund.cut _ _ _ _ site)chosen go).
Qed.

Local Lemma from_bank G p a d h Z (bank:Bank.site G p a(Startup.price d h))
 (paid:Ledger.inputs G a d h)
 (out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 eapply(Fund.start G p a(Startup.price d h)Z bank);intros J f mv dest ready.
 exact(from_funded J dest(act f a)(rn f d)(rn f h)_ ready
  (Ledger.move _ _ _ _ _ _ mv paid)(Root.paid_move _ _ _ _ _ _ mv out)(Readback.move _ _ _ _ _ _ _ mv go)).
Qed.

Local Lemma from_cuts G W R V H L K CW CR a d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))
 (paid:Ledger.inputs G a d h)(out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 eapply(Bank.prepare G W R V H L K CW CR a(Startup.price d h)Z source body operand raw cuts).
 intros J f mv p bank.
 exact(from_bank J p(act f a)(rn f d)(rn f h)_ bank(Ledger.move _ _ _ _ _ _ mv paid)
  (Root.paid_move _ _ _ _ _ _ mv out)(Readback.move _ _ _ _ _ _ _ mv go)).
Qed.

Theorem from_link G W R V H L K CW CR PW PH degree annotation a d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(Cuts.hit PW PH degree annotation a))
 (paid:Ledger.inputs G a d h)(go:use G a d h Z):derives G Z.
Proof.
 eapply(Cuts.from_link G W R V H L K CW CR PW PH degree annotation a d h Z source body operand raw pass link paid).
 intros J f mv T U P z orig rows cap.
 pose proof(mv _ body)as par;rewrite Computation.old_body_ren in par.
 pose proof(mv _ operand)as arg;rewrite Computation.old_operand_ren in arg.
 assert(bills:Ledger.inputs J z(rn f d)(rn f h)).
 { destruct(Ledger.move _ _ _ _ _ _ mv paid);constructor;assumption. }
 exact(from_cuts J _ _ _ _ _ _ U P z(rn f d)(rn f h)_
  (Models.move _ _ _ _ _ _ _ _ _ mv source)par arg orig rows bills cap
  (Readback.move _ _ _ _ _ _ _ mv go)).
Qed.
End PhysicalRoot.
Print Assumptions from_link.

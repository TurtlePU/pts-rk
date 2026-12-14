(** One retained lambda at the body of a physical firing. The old body and
    operand pairs generate the sole active operand, both shifted lookup
    alternatives, and the dependent classifier cut. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Ledger Leaves Rows.
From ManuscriptRetainedRoot Require Cuts Bank Fund Launch Cost Output.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition use := Output.use.
Definition shape := Launch.shape.
Definition hit := Cuts.hit.
Definition leaf k kind tail:=Eq k(unary(Leaves.tag kind)tail).
Lemma leaf_ren k kind tail f:rename_formula f(leaf k kind tail)=leaf(rn f k)kind(rn f tail).
Proof. unfold leaf;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma paid_move G J f a d h (mv:TypingViews.moves G J f)(cap:Cuts.paid G a(Ledger.payload d h)):
 Cuts.paid J(act f a)(Ledger.payload(rn f d)(rn f h)).
Proof. destruct cap as [s l t];constructor;[exact(mv _ s)|exact(mv _ l)|exact(mv _ t)]. Qed.

Theorem from_bank G p a ca cb A b B k kind tail d h Z (site:Bank.site G p a(Cost.reserve d h))
 (oldkey:derives G(shape a ca cb A b B k))(tag:derives G(leaf k kind tail))
 (paid:Ledger.inputs G a d h)(out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 eapply(Fund.start G p a(Cost.reserve d h)Z site);intros J f mv dest ready.
 pose proof(mv _ oldkey)as key;rewrite Launch.shape_ren in key.
 pose proof(mv _ tag)as short;rewrite leaf_ren in short.
 pose(chosen:=Launch.run J dest(act f a)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)
 kind(rn f tail)(rn f d)(rn f h)ready key short(Ledger.move _ _ _ _ _ _ mv paid)(paid_move _ _ _ _ _ _ mv out)).
 exact(Output.publish J dest(act f a)(rn f d)(rn f h)_ (Fund.receiver _ _ _ _ ready)
  (Fund.cut _ _ _ _ ready)chosen(Output.move _ _ _ _ _ _ _ mv go)).
Qed.

Theorem from_cuts G W R V H L K CW CR a ca cb A b B k kind tail d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))(oldkey:derives G(shape a ca cb A b B k))
 (tag:derives G(leaf k kind tail))(paid:Ledger.inputs G a d h)(out:Cuts.paid G a(Ledger.payload d h))
 (go:use G a d h Z):derives G Z.
Proof.
 eapply(Bank.prepare G W R V H L K CW CR a(Cost.reserve d h)Z source body operand raw cuts).
 intros J f mv p bank;pose proof(mv _ oldkey)as key;rewrite Launch.shape_ren in key.
 pose proof(mv _ tag)as short;rewrite leaf_ren in short.
 exact(from_bank J p(act f a)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)kind(rn f tail)(rn f d)(rn f h)_
 bank key short(Ledger.move _ _ _ _ _ _ mv paid)(paid_move _ _ _ _ _ _ mv out)(Output.move _ _ _ _ _ _ _ mv go)).
Qed.

Theorem from_link G W R V H L K CW CR PW PH degree annotation kind a ca cb A b B k tail d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(hit PW PH degree annotation a))
 (oldkey:derives G(shape a ca cb A b B k))(tag:derives G(leaf k kind tail))(paid:Ledger.inputs G a d h)
 (go:use G a d h Z):derives G Z.
Proof.
 eapply(Cuts.from_link G W R V H L K CW CR PW PH degree annotation a d h Z source body operand raw pass link paid).
 intros J f mv T U P z orig rows cap.
 pose proof(mv _ oldkey)as key;rewrite Launch.shape_ren in key.
 pose proof(mv _ tag)as short;rewrite leaf_ren in short.
 pose proof(mv _ body)as par;rewrite Computation.old_body_ren in par.
 pose proof(mv _ operand)as arg;rewrite Computation.old_operand_ren in arg.
 assert(bills:Ledger.inputs J z(rn f d)(rn f h)).
 { destruct(Ledger.move _ _ _ _ _ _ mv paid);constructor;assumption. }
 exact(from_cuts J _ _ _ _ _ _ U P z (rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)kind(rn f tail)
 (rn f d)(rn f h)_ (Models.move _ _ _ _ _ _ _ _ _ mv source)par arg orig rows key short bills cap
 (Output.move _ _ _ _ _ _ _ mv go)).
Qed.
Print Assumptions from_link.

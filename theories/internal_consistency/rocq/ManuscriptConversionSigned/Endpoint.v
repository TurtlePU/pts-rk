(** Substitute a scoped erased operand into an actual signed certificate in
    the existing frame. The price follows the chosen operand and source key. *)
From Stdlib Require Import List.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptConversionSigned Require Import Branch.
From ManuscriptConversionSigned Require Induction Funding Contraction Contexts Logic Ticket.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Lemma cases i:Branch.branch i.
Proof. destruct i;first[exact Contraction.beta|apply Contexts.left_case|apply Contexts.right_case|
 exact Logic.reflexive_case|exact Logic.reduce_case|exact Logic.sym_case|exact Logic.trans_case]. Qed.
Definition bounded_rows:Funding.economic:=Induction.from_rows cases.
Theorem in_frame G e b n k z d s t x y r h
 (setup:derives G(Frame.setup e))(signed:derives G(fact(e 1)(Succ(e 0))(Fold.opcode_of b)[Succ n;d;s;t]))
 (active:derives G(Operand.active e n k z))(left:derives G(Operand.cut e k z s x))(right:derives G(Operand.cut e k z t y))
 (operand_price:derives G(Le z(Double.ceiling r)))(key_price:derives G(Le d(Double.ceiling h))):
 derives G(Ticket.packet e b n x y r h).
Proof. exact(Funding.select bounded_rows G e b n k z d s t x y r h setup signed active left right operand_price key_price). Qed.
Print Assumptions in_frame.

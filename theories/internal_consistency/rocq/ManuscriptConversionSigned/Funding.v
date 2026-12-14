(** Split on the two actual certificate bounds inside EA. The older
    structural substitution already writes a witness within the table
    allowance, so only the smaller economic bound needs the sharp induction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticTermTowerBounds.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedLift Require Profile.
From ManuscriptSignedSubstitution Require Import Endpoint.
From ManuscriptConversionSigned Require Ticket Request.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition economic := forall G e b n k z d s t x y r h,
 derives G(setup e)->derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t])->
 derives G(active e n k z)->derives G(cut e k z s x)->derives G(cut e k z t y)->
 derives G(Request.fees e z d r h)->derives G(Ticket.packet e b n x y r h).
Lemma select (small:economic) G e b n k z d s t x y r h
 (F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t]))
 (A:derives G(active e n k z))(L:derives G(cut e k z s x))(R:derives G(cut e k z t y))
 (operand:derives G(Le z(Double.ceiling r)))(source:derives G(Le d(Double.ceiling h))):
 derives G(Ticket.packet e b n x y r h).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G(Profile.limit r h)(Answer.price e))| |].
 - eapply small;[apply under;exact F|apply under;exact old|apply under;exact A|apply under;exact L|apply under;exact R|].
   apply and_intro;[apply under;exact operand|apply and_intro;[apply under;exact source|apply here]].
 - pose(answer:=Endpoint.from_rows G e b n k z d s t x y F old A L R).
   match goal with |-derives (?T :: _) _=>pose(held:=under G T _ answer);pose(order:=ArithmeticCallBounds.forget_successor _ _ _(here G T)) end.
   eapply Answer.take;[exact held|];intros J f mv key paid row trace;rewrite Ticket.ren.
   eapply Ticket.put;[exact row|]. eapply transitive;[exact paid|].
   pose proof(mv _ order)as cost;cbn [rename_formula]in cost;unfold Answer.price in cost|-*.
   rewrite ArithmeticTermTowerBounds.iterate_rename in cost;exact cost.
Qed.
Print Assumptions select.

(** Fund the signed and typed traversals once at the physical deletion root. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptReachRoot Require Layout.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptRetainedRoot Require Cuts Fund.
From ManuscriptRetainedGeneral Require Initial Readback.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptConversionPrice Require Reserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition payload:=Reserve.reserve.
Definition price r h:=Readback.price(Reserve.padded r h)h.
Lemma ledger G a r h (old:Ledger.inputs G a r h):Ledger.inputs G a(Reserve.padded r h)h.
Proof. destruct old;constructor;first[assumption|eapply transitive;[eassumption|apply Double.mono,Reserve.raw_le]]. Qed.
Lemma outputs G a r h (old:Cuts.paid G a(Ledger.payload r h)):
 Cuts.paid G a(Ledger.payload(Reserve.padded r h)h).
Proof.
 assert(raise:derives G(Le(Ledger.payload r h)(Ledger.payload(Reserve.padded r h)h))).
 { apply Double.mono,ArithmeticAdditionOrder.left_monotone,Reserve.raw_le. }
 destruct old;constructor;(eapply transitive;[eassumption|exact raise]).
Qed.
Theorem initialize G p a M r h (bank:Fund.data G p a(price r h))
 (old:Ledger.inputs G a r h)(out:Cuts.paid G a(Ledger.payload r h)):
 (Step.prices G(Initial.params p M)(Layout.coords a)(Layout.request p a)(payload r h)h *
  derives G(Reserve.extra(Layout.request p a)r(payload r h)h))%type.
Proof.
 split.
 - exact(Initial.prices G p a M(Reserve.padded r h)h bank(ledger _ _ _ _ old)(outputs _ _ _ _ out)).
 - exact(and_intro _ _ _ (Ledger.operand_full _ _ _ _ old)(reflexive _ _)).
Qed.
Print Assumptions initialize.

(** Install the signed equation on the exact key that was priced.
    The storage seed B can be chosen independently of digit h. *)
From ManuscriptPricedJoin Require Key.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation sc W R n t := (fact R (Succ W) Scope [n;t]).
Local Abbreviation sub W R u b x := (fact R (Succ W) Substitute [Zero;u;b;x]).
Local Abbreviation red := (SignedRows.redex TypingProgram.dummy).
Local Abbreviation le G x y := (derives G (Le x y)).

Lemma both_key G h s u t v p
 (bs:le G s(Q h)) (bu:le G u(Q h)) (bt:le G t(Q h)) (bv:le G v(Q h)) (bp:le G p(Q h)) :
 le G (BetaJoin.both_code s u t v p) (Key.cap 21 h).
Proof.
 apply (Key.paid Key.two G (SignedRows.regs [s;u;t;v;p]) h).
 intros [|[|[|[|[|i]]]]];cbn [SignedRows.regs nth];try assumption;destruct i;apply zero.
Qed.
Lemma finish_key G h t v p (bt:le G t(Q h)) (bv:le G v(Q h)) (bp:le G p(Q h)) :
 le G (BetaJoin.finish_code t v p) (Key.cap 15 h).
Proof.
 apply (Key.paid Key.one G (SignedRows.regs [Zero;Zero;t;v;p]) h).
 intros [|[|[|[|[|i]]]]];cbn [SignedRows.regs nth];try assumption;try apply zero;destruct i;apply zero.
Qed.

Lemma trans_key G h p q (bp:le G p(Q h)) (bq:le G q(Q h)) :
 le G (binary ETrans p q) (Key.cap 5 h).
Proof.
 apply (Key.paid (Key.join (Key.field 0) (Key.field 1)) G (SignedRows.regs [p;q]) h).
 intros [|[|i]];cbn [SignedRows.regs nth];try assumption;destruct i;apply zero.
Qed.
Lemma sym_key G h p (bp:le G p(Q h)) : le G (unary ESym p) (Key.cap 5 h).
Proof.
 apply (Key.paid (Key.unary_key ESym (Key.field 0)) G (fun _=>p) h);intros;exact bp.
Qed.

Definition written V H n p x y cap := And (Le p cap) (SignedRows.row V H n p x y).
Local Ltac raw_slot receipt i price := exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ i receipt) price).
Lemma install G V H W R n s u x t v y p B
 (M:derives G(six V H W R)) (space:le G (BetaJoin.limit B) V) (w:le G W B) (slot:le G p B)
 (ann:derives G(sc W R n TypingProgram.dummy)) (ls:derives G(sc W R (Succ n) s))
 (lu:derives G(sc W R n u)) (rs:derives G(sc W R (Succ n) t)) (rv:derives G(sc W R n v))
 (lc:derives G(sub W R u s x)) (rc:derives G(sub W R v t y))
 (middle:derives G(SignedRows.row V H n p (red s u) (red t v)))
 :
 derives G(SignedRows.row V H n (BetaJoin.both_code s u t v p) x y).
Proof.
 apply (BetaJoin.both G V H W R n s u x t v y p B M space);try assumption.
 intros [|[|[|[|[|[|[|[|i]]]]]]]];cbn [SignedRows.regs nth];
 first [raw_slot lu 0 w|raw_slot ls 1 w|raw_slot lu 1 w|raw_slot lc 3 w|raw_slot rs 1 w|
        raw_slot rv 1 w|raw_slot rc 3 w|exact slot|destruct i as [|[|i]];apply zero].
Qed.

Theorem contracta G V H W R n s u x t v y p B h
 (M:derives G(six V H W R)) (space:le G (BetaJoin.limit B) V) (w:le G W B) (slot:le G p B)
 (ann:derives G(sc W R n TypingProgram.dummy)) (ls:derives G(sc W R (Succ n) s))
 (lu:derives G(sc W R n u)) (rs:derives G(sc W R (Succ n) t)) (rv:derives G(sc W R n v))
 (lc:derives G(sub W R u s x)) (rc:derives G(sub W R v t y))
 (middle:derives G(SignedRows.row V H n p (red s u) (red t v)))
 (bs:le G s(Q h)) (bu:le G u(Q h)) (bt:le G t(Q h)) (bv:le G v(Q h)) (bp:le G p(Q h)) :
 derives G(written V H n (BetaJoin.both_code s u t v p) x y (Key.cap 21 h)).
Proof.
 apply and_intro;[exact (both_key _ _ _ _ _ _ _ bs bu bt bv bp)|].
 exact (install _ _ _ _ _ _ _ _ _ _ _ _ _ _ M space w slot ann ls lu rs rv lc rc middle).
Qed.

Theorem finish G V H W R n z t v y p B h
 (M:derives G(six V H W R)) (space:le G (BetaJoin.limit B) V)
 (w:le G W B) (slot:le G p B) (start:le G z B)
 (ann:derives G(sc W R n TypingProgram.dummy)) (body:derives G(sc W R (Succ n) t))
 (arg:derives G(sc W R n v)) (cut:derives G(sub W R v t y))
 (middle:derives G(SignedRows.row V H n p z (red t v)))
 (bt:le G t(Q h)) (bv:le G v(Q h)) (bp:le G p(Q h)) :
 derives G(written V H n (BetaJoin.finish_code t v p) z y (Key.cap 15 h)).
Proof.
 apply and_intro;[exact (finish_key _ _ _ _ _ bt bv bp)|].
 apply (BetaJoin.finish G V H W R n z t v y p B M space);try assumption.
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [SignedRows.regs nth];
 first [apply zero|raw_slot arg 0 w|raw_slot body 1 w|raw_slot arg 1 w|
        raw_slot cut 3 w|exact slot|exact start|destruct i;apply zero].
Qed.
Print Assumptions contracta.
Print Assumptions finish.

(** The three contextual lifts can use one side allowance and two proof
    allowances. Only the displayed source height enters this calculation. *)
From ManuscriptPricedJoin Require Key Pair.
From ManuscriptPricedLift Require Profile.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require TypingProgram.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Definition side h := Storage.steps 9 h.
Definition level d h := Storage.steps 24 (Profile.base d h).
Definition first h := level (side h) h.
Definition second h := level (side h) (first h).
Definition height h := Storage.steps 21 (second h).
Definition price h := Q (height h).
Lemma grow G d h : derives G (Le h (level d h)).
Proof. eapply transitive;[apply Profile.raw|apply Physical.steps_grow]. Qed.
Lemma original G h : derives G (Le (Q h) (Q (second h))).
Proof. apply Double.mono;eapply transitive;apply grow. Qed.
Lemma side_ren h f : rename_term f (side h)=side(rename_term f h). Proof. reflexivity. Qed.
Lemma price_ren h f : rename_term f (price h)=price(rename_term f h). Proof. reflexivity. Qed.
Lemma annotation G h : derives G (Le TypingProgram.dummy (Q (side h))).
Proof.
 eapply transitive;[exact(Key.paid Key.dummy G (fun _=>Zero) h (fun _=>zero G _))|
   exact(Pair.grow 5 9 G h ltac:(lia))].
Qed.
Lemma abstraction G h t (bt:derives G(Le t(Q h))) :
 derives G (Le (TypingProgram.lam TypingProgram.dummy t) (Q (side h))).
Proof. exact(Key.paid (Key.binary_key TLam Key.dummy (Key.field 0)) G (fun _=>t) h (fun _=>bt)). Qed.

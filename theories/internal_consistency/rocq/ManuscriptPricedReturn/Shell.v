(** Price the four actual slots of the final conversion.  Visible
    classifiers and proof numbers have the same polynomial tuple encoding. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticTypedSourceApplicationRules
 ArithmeticNumeralDeductions ArithmeticTreeCodes.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double Renewal Physical.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptOperandWeakening Require Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Definition key := CertificateJoin.conversion_code.
Definition height (h : term) := Storage.steps 38 h.
Lemma key_ren A B c e f :
 rename_term f (key A B c e) = key (rename_term f A) (rename_term f B) (rename_term f c) (rename_term f e).
Proof. unfold key, CertificateJoin.conversion_code, TypingProgram.node.
 rewrite ArithmeticArgumentPruning.unary_rename, ArithmeticTypedSourceApplicationRules.codes_rename; reflexivity. Qed.

Lemma atom_price G d tag : derives G (Le (atom tag) (Q (Storage.steps 3 d))).
Proof.
 eapply transitive; [|apply Double.tiny].
 change (derives G (Le (numeral (tag_number tag)) (numeral 32))).
 apply ArithmeticNumeralDeductions.order; pose proof (tag_bound tag); lia.
Qed.

Lemma list_price G d xs (bounds : Install.fit G (Q d) xs) :
 derives G (Le (codes xs) (Q (Storage.steps (7 * length xs) (Storage.steps 3 d)))).
Proof.
 induction xs as [|x xs rest].
 - apply atom_price.
 - replace (7 * length (x :: xs)) with (7 + 7 * length xs) by (cbn [length]; lia).
   rewrite <- Renewal.steps_join. apply Double.join.
   + eapply transitive; [apply bounds; now left|].
     eapply transitive; [apply (Double.bump 3)|apply Double.bump].
   + apply rest. intros a inside. apply bounds; now right.
Qed.

Theorem charge G d A B c e (bounds : Install.fit G (Q d) [A;B;c;e]) :
 derives G (Le (key A B c e) (Q (height d))).
Proof.
 pose proof (list_price G d [A;B;c;e] bounds) as fields.
 change (derives G (Le (key A B c e) (Q (Storage.steps 7 (Storage.steps 28 (Storage.steps 3 d)))))).
 apply Double.join; [eapply transitive; [apply atom_price|apply Double.bump]|exact fields].
Qed.
Print Assumptions charge.

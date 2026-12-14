(** Price the written registers of the signed constructors by evaluating
    their pairing syntax. Each leaf variable can have its own height. *)
From Stdlib Require Import Arith.PeanoNat.
From ManuscriptPricedJoin Require Pair.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNumeralDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q := Double.ceiling.
Definition cap k d := Q (Storage.steps k d).

Inductive expression := field (i:nat) | symbol (tag:tag) | pair (x y:expression).
Fixpoint value e (a:nat->term) :=
 match e with field i=>a i | symbol t=>atom t | pair x y=>pair_term (value x a) (value y a) end.
Definition tag_height t := if Nat.leb (tag_number t) 2 then 0 else 3.
Fixpoint height e (h:nat->nat) :=
 match e with field i=>h i | symbol t=>tag_height t
 | pair x y=>2+max 1 (max (height x h) (height y h)) end.

Theorem bound e G a h d
 (fields:forall i, derives G (Le (a i) (cap (h i) d))) :
 derives G (Le (value e a) (cap (height e h) d)).
Proof.
 induction e as [i|tag|x L y R]; cbn [value height].
 - apply fields.
 - unfold tag_height. destruct (Nat.leb (tag_number tag) 2) eqn:low.
   + eapply transitive;[|apply Double.below_two]. apply ArithmeticNumeralDeductions.order,Nat.leb_le,low.
   + eapply transitive;[|apply Double.tiny]. apply ArithmeticNumeralDeductions.order.
     pose proof (tag_bound tag);lia.
 - remember (max 1 (max (height x h) (height y h))) as k eqn:E.
   destruct k as [|k];[exfalso;lia|]. apply (Pair.cell G (Storage.steps k d)).
   + eapply transitive;[exact L|apply (Pair.grow _ (S k));lia].
   + eapply transitive;[exact R|apply (Pair.grow _ (S k));lia].
Qed.

Definition unary_key t e := pair (symbol t) e.
Definition binary_key t e f := unary_key t (pair e f).
Definition dummy := unary_key TSort (unary_key PEven (symbol POne)).
Definition beta b u := unary_key EReduce (unary_key SContract (pair dummy (pair b u))).
Definition red b u := binary_key TApp (binary_key TLam dummy b) u.
Definition join := binary_key ETrans.
Definition finish b u p := join p (beta b u).
Definition both b u t v p := finish t v (join (unary_key ESym (beta b u)) p).
Definition uniform (_:nat) := 0.
Definition fee e := height e uniform.
Lemma paid e G a d (fit:forall i, derives G (Le (a i) (Q d))) :
 derives G (Le (value e a) (cap (fee e) d)).
Proof. apply bound,fit. Qed.

(** The order is [body; operand; body; operand; middle proof]. *)
Definition two := both (field 0) (field 1) (field 2) (field 3) (field 4).
Definition one := finish (field 2) (field 3) (field 4).
Lemma both_height : fee two = 21. Proof. reflexivity. Qed.
Lemma finish_height : fee one = 15. Proof. reflexivity. Qed.
Print Assumptions bound.

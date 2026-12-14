(** Price the key of the six actual selector contractions, including the
    application contexts carried by the intermediate steps. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticNumeralDeductions.
From AgreementIntegration Require Import AgreementChurchSelector AgreementSelectorScope.
From ManuscriptProjectionCost Require SelectorKey Projected Prices.
From ManuscriptPricedJoin Require Pair Key.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Local Abbreviation Q := Double.ceiling.
Local Abbreviation cap := Key.cap.

Fixpoint height (s:SelectorKey.shell) :=
 match s with
 | SelectorKey.slot _ => 0
 | SelectorKey.digit _ => 3
 | SelectorKey.pair a b => 2 + max 1 (max (height a) (height b))
 end.
Fixpoint digit_bound (s:SelectorKey.shell) :=
 match s with
 | SelectorKey.slot _ => 0
 | SelectorKey.digit i => i
 | SelectorKey.pair a b => max (digit_bound a) (digit_bound b)
 end.

Lemma count G s v h (digits:digit_bound s <= 32)
 (inputs:forall i, derives G (Le (v i) (Q h))) :
 derives G (Le (SelectorKey.value s v) (cap (height s) h)).
Proof.
 induction s as [i|i|a L b R]; cbn [SelectorKey.value height digit_bound] in *.
 - apply inputs.
 - eapply transitive;[apply ArithmeticNumeralDeductions.order;exact digits|apply Double.tiny].
 - remember (max 1 (max (height a) (height b))) as k eqn:E.
   assert (pos:1<=k) by (lia).
   destruct k as [|k];[lia|]. apply (Pair.cell G (Storage.steps k h)).
   + eapply transitive;[apply L;lia|apply (Pair.grow _ (S k));lia].
   + eapply transitive;[apply R;lia|apply (Pair.grow _ (S k));lia].
Qed.

Definition selector_fee f := height (SelectorKey.shape f).
Lemma evaluated G f v h (bounds:Projected.fits G (Q h) v) :
 derives G (Le (Projected.physical f v) (cap (selector_fee f) h)).
Proof.
 change (derives G (Le (SelectorKey.key f (Projected.registers v 0)
     (Projected.registers v 1) (Projected.registers v 2)
     (Projected.registers v 3) (Projected.registers v 4) (Projected.registers v 5)) (cap (selector_fee f) h))).
 rewrite <-SelectorKey.represented. apply count;[destruct f;vm_compute;lia|exact bounds].
Qed.

Definition sandwich := Key.join
 (Key.join (Key.unary_key ESym (Key.field 0)) (Key.field 1)) (Key.field 2).
Lemma sandwich_fee : Key.fee sandwich = 13.
Proof. reflexivity. Qed.
Lemma composed G l m r h
 (L:derives G (Le l (Q h)))(M:derives G (Le m (Q h)))(R:derives G (Le r (Q h))) :
 derives G (Le (Prices.chain l m r) (cap 13 h)).
Proof. apply (Key.paid sandwich G (fun i=>nth i [l;m;r] Zero) h).
 intros [|[|[|i]]];cbn[nth];first[assumption|destruct i;apply zero]. Qed.

Eval vm_compute in (map selector_fee [first_grade;second_grade;domain;codomain]).
Print Assumptions evaluated.
Print Assumptions composed.

Lemma uniform f : selector_fee f = 67. Proof. destruct f;reflexivity. Qed.

(** The selector is the operand in the first physical contraction. A zero
    register instantiation already pays for this closed argument. *)
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticPairDeductions.
Lemma side G f h : derives G (Le (selector f) (cap 67 h)).
Proof.
 pose (v:=fun _:nat=>Zero).
 assert (K:derives G (Le (SelectorKey.key f Zero Zero Zero Zero Zero Zero) (cap 67 h))).
 { replace 67 with (selector_fee f) by apply uniform.
   change (derives G (Le (SelectorKey.key f (v 0)(v 1)(v 2)(v 3)(v 4)(v 5)) (cap (selector_fee f) h))).
   rewrite <-SelectorKey.represented. apply count;[destruct f;vm_compute;lia|intro;apply zero]. }
 eapply transitive;[|exact K].
 unfold SelectorKey.key,SelectorKey.join,SelectorKey.one,AgreementSelectorBeta.ticket.
 do 5 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]).
 do 4 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 apply reflexive.
Qed.
Print Assumptions side.

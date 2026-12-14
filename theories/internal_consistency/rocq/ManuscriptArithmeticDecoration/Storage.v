(** A double exponential in the physical proof code suffices for the tagger.
    Arbitrary typed children pay for their two outputs at their own roots. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticTreeCodes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack
 ArithmeticExponentialSlack ArithmeticPairDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNumeralDeductions ArithmeticSuccessorDeductions
 ArithmeticExponentLaws ArithmeticEquality ArithmeticLogicalDeductions.
From ManuscriptArithmeticDecoration Require Import SubjectTags.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition exponent c := Exp (ambient c).
Definition paid c u := envelope (exponent c) u.
Definition ceiling c := Exp (level 4 (exponent c)).
Definition middle k a := Add (pair_term (nc (number k)) (codes (map a (seq 1 (fields k)))))
                             (codes (map a (seq (S (fields k)) (kids k)))).
Fixpoint steps n x := match n with 0=>x | S m=>Succ (steps m x) end.

Definition grow G x y u (H : derives G (Le x y)) (U : derives G (paid x u)) : derives G (paid y u).
Proof. eapply enlarge; [apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,H|exact U]. Defined.
Definition raw G x u (U : derives G (Le u x)) : derives G (paid x u).
Proof.
  eapply enlarge; [apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|].
  eapply transitive; [apply ArithmeticAdditionOrder.left_monotone,U|apply value_envelope].
Defined.
Definition room G x : derives G (Le (numeral 5) (exponent x)).
Proof. eapply transitive; [apply ambient_small|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition leaf G x t (tiny : ArithmeticTreeCodes.tag_number t <= 16) :
 derives G (paid x (atom t)).
Proof. apply small_literal; [exact tiny|apply room]. Defined.
Definition advance G x : derives G (Le (level 2 (exponent x)) (exponent (Succ x))).
Proof.
  eapply transitive; [apply ArithmeticExponentialSlack.binary_exponential|].
  apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap,reflexive.
Defined.
Definition unary_cell G x k u (small : ArithmeticTreeCodes.tag_number k <= 16)
 (U : derives G (paid x u)) : derives G (paid (Succ x) (unary k u)).
Proof.
  eapply enlarge; [apply advance|].
  eapply enlarge; [apply next_increases|apply pair_envelope; [apply leaf,small|exact U]].
Defined.
Definition binary_cell G x k u v (small : ArithmeticTreeCodes.tag_number k <= 16)
 (U : derives G (paid x u)) (V : derives G (paid x v)) : derives G (paid (Succ x) (binary k u v)).
Proof.
  eapply enlarge; [apply advance|]; apply pair_envelope.
  - eapply enlarge; [apply next_increases|apply leaf,small].
  - exact (pair_envelope _ _ _ _ U V).
Defined.

Lemma plus_steps n G x : derives G (Eq (Add (numeral n) x) (steps n x)).
Proof.
  induction n; [apply ArithmeticAdditionOrder.left_zero|].
  eapply ArithmeticEquality.transitivity; [apply ArithmeticSuccessorDeductions.left_successor|apply successor,IHn].
Defined.
Lemma pair_space n (h:n<=32) G x y :
 derives G (Le (steps n (Add x y)) (pair_term x y)).
Proof.
  eapply left_equality; [apply plus_steps|]; unfold pair_term.
  eapply transitive; [|apply ArithmeticAdditionCancellation.extend_right].
  apply ArithmeticAdditionOrder.monotone; [apply ArithmeticNumeralDeductions.order,h|apply ArithmeticPairDeductions.square_lower].
Defined.
Lemma root_space n (h:n<=32) G k a : derives G (Le (steps n (middle k a)) (node k a)).
Proof.
  eapply transitive; [apply pair_space,h|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Defined.

Definition output_bound G V k a t m (C : derives G (Le (node k a) V))
 (T : derives G (paid (node k a) t)) (M : derives G (paid (node k a) m)) :
 derives G (Le (invoke Tree [node k a;t;m]) (ceiling V)).
Proof.
  apply ArithmeticCallEnvelope.call_bound; [apply room|].
  repeat split; [apply raw,C|eapply grow;eassumption|eapply grow;eassumption].
Defined.

Print Assumptions root_space.
Print Assumptions output_bound.

(** Charge Church constructors and the two polynomial shifts to the original source node. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPairSquaring ArithmeticPolynomialShiftEnvelope ArithmeticNumericSlack ArithmeticNumericEnvelopes
 ArithmeticPairDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticCallBounds ArithmeticTreeCodes ArithmeticNaturalTotality ArithmeticSuccessorDeductions.
From ManuscriptArithmeticDecoration Require Import Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma shifted G x a u (A:derives G(Storage.paid x a))(U:derives G(Le u(ArithmeticPairSquaring.square a))):
 derives G(Storage.paid(Succ x)u).
Proof. eapply ArithmeticCallEnvelope.enlarge;[|apply(ArithmeticPolynomialShiftEnvelope.below _ _ _ _ U (ArithmeticPolynomialShiftEnvelope.square _ _ _ A))].
 eapply transitive;[|apply Storage.advance];apply ArithmeticCallEnvelope.next_increases. Qed.
Lemma steps_mono n G x y (H:derives G(Le x y)):derives G(Le(steps n x)(steps n y)).
Proof. induction n;[exact H|apply ArithmeticSuccessorDeductions.successor_monotone,IHn]. Qed.
Local Ltac below:=first[apply reflexive|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
 apply successor_right;below].
Local Lemma digit G x (odd:bool):derives G(paid(Succ x)(if odd then nc 3 else nc 2)).
Proof. destruct odd.
 - change (derives G(paid(Succ x)(unary POdd (nc 1))));apply unary_cell;[cbn [tag_number];lia|apply leaf with(t:=POne);cbn [tag_number];lia].
 - change (derives G(paid(Succ x)(unary PEven (nc 1))));apply unary_cell;[cbn [tag_number];lia|apply leaf with(t:=POne);cbn [tag_number];lia]. Qed.
Local Ltac build:=first[
 lazymatch goal with
 | |- derives _ (paid _ (binary ?t _ _))=>apply binary_cell;[cbn [tag_number];lia|build|build]
 | |- derives _ (paid _ (unary ?t _))=>apply unary_cell;[cbn [tag_number];lia|build]
 | |- derives _ (paid _ (nc 2))=>apply(digit _ _ false)
 | |- derives _ (paid _ (nc 3))=>apply(digit _ _ true)
 | |- derives _ (paid _ (nc 0))=>apply leaf with(t:=NZero);cbn [tag_number];lia
 | |- derives _ (paid _ (nc 1))=>apply leaf with(t:=POne);cbn [tag_number];lia end|
 lazymatch goal with U:derives _ (Le ?u(ArithmeticPairSquaring.square ?a)) |- derives _ (paid _ ?u)=>
  eapply (shifted _ _ a);[build|exact U] end|
 lazymatch goal with H:derives _ (paid ?c ?u) |-derives _ (paid _ ?u)=>eapply (grow _ c);[below|exact H] end].
Local Ltac unfold_codes:=cbv beta iota zeta delta [Storage.steps TypingProgram.pi_code TypingProgram.universe TypingProgram.tuple
 TypingProgram.ap TypingProgram.lam TypingProgram.var TypingProgram.sort TypingProgram.dummy].
Local Lemma surplus G t x y:derives G(Le(steps 20(Add x y))(binary t x y)).
Proof. eapply transitive;[apply pair_space;lia|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Lemma sort_paid G a i high (n:derives G(Le i a))
 (code:derives G(ArithmeticPairEnvelope.envelope(ArithmeticNumericEnvelopes.ambient(plus3 i))high)):
 derives G(paid(sort a)(universe high)).
Proof.
 assert(H:derives G(paid(plus3 a)high)).
 { eapply ArithmeticCallEnvelope.enlarge;[|exact code]. eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone;
   do 3 apply ArithmeticSuccessorDeductions.successor_monotone;exact n|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. }
 eapply grow with(x:=steps 20 a);[eapply transitive;[apply steps_mono,ArithmeticDigitBounds.extend_left|apply pair_space;lia]|].
 unfold_codes;unfold plus3 in H;build.
Qed.
Lemma app_paid G x y a b (A:derives G(paid x a))(B:derives G(paid y b)):derives G(paid(ap x y)(ap a b)).
Proof. eapply grow;[apply surplus|];unfold_codes;build. Qed.
Lemma lam_paid G x y b (B:derives G(paid y b)):derives G(paid(lam x y)(lam dummy b)).
Proof. eapply grow;[apply surplus|];unfold_codes;build. Qed.
Lemma pi_paid G x y a b u v (A:derives G(paid x a))(B:derives G(paid y b))
 (left:derives G(Le u(ArithmeticPairSquaring.square a)))(right:derives G(Le v(ArithmeticPairSquaring.square(lam dummy b)))):
 derives G(paid(binary TPi x y)(pi_code(nc 3)(nc 3)u v)).
Proof. eapply grow;[apply surplus|];unfold TypingProgram.lam,TypingProgram.dummy,TypingProgram.sort in right;unfold_codes;build. Qed.
Print Assumptions sort_paid.
Print Assumptions pi_paid.

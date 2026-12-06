(** Pay for arbitrary tag fields in a full product and every hidden annotation
    in Code using the physical source term alone. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftPolynomial
 ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalCodeEnvelope ArithmeticNaturalTotality
 ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticNumericFiniteModel ArithmeticSuccessorDeductions ArithmeticPairSquaring ArithmeticPairDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptProbeDepth Require DepthCalls.
From ManuscriptArithmeticDecoration Require Import Storage.
From ManuscriptUntaggedErasure Require ErasureStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Ltac parent:=first[apply ArithmeticCallBounds.forget_successor,DepthCalls.bin_left|
 apply ArithmeticCallBounds.forget_successor,DepthCalls.bin_right|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Lemma tag_code G a i h (N:derives G(Le i a))
 (H:derives G(ArithmeticPairEnvelope.envelope(ArithmeticNumericEnvelopes.ambient(plus3 i))h)):
 derives G(paid(plus3 a)h).
Proof. eapply ArithmeticCallEnvelope.enlarge;[|exact H];eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone;
 do 3 apply ArithmeticSuccessorDeductions.successor_monotone;exact N|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Qed.
Lemma tags G a b x : derives G(And(Le(plus3 a)(ap(ap(sort a)(sort b))x))(Le(plus3 b)(ap(ap(sort a)(sort b))x))).
Proof.
 pose(f:=ap(sort a)(sort b)).
 assert(A:derives G(Le(Succ(Succ a))f))by(eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.right_bound|exact(DepthCalls.bin_left G TApp (sort a)(sort b))]).
 assert(B:derives G(Le(Succ(Succ b))f))by(eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.right_bound|exact(DepthCalls.bin_right G TApp (sort a)(sort b))]).
 apply and_intro.
 - exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ A)(DepthCalls.bin_left G TApp f x)).
 - exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ B)(DepthCalls.bin_left G TApp f x)). Qed.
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
  eapply (ErasureStorage.shifted _ _ a);[build|exact U] end|
 lazymatch goal with H:derives _ (paid ?c ?u) |-derives _ (paid _ ?u)=>eapply (grow _ c);[below|exact H] end].
Local Ltac unfold_codes:=cbv beta iota zeta delta [Storage.steps TypingProgram.pi_code TypingProgram.universe TypingProgram.tuple
 TypingProgram.ap TypingProgram.lam TypingProgram.var TypingProgram.sort TypingProgram.dummy].
Lemma product G a b x y h g u v xs ys (A:derives G(paid x u))(B:derives G(paid y v))
 (H:derives G(paid(plus3 a)h))(K:derives G(paid(plus3 b)g))
 (S:derives G(Le xs(ArithmeticPairSquaring.square u)))(T:derives G(Le ys(ArithmeticPairSquaring.square(lam dummy v)))):
 derives G(paid(prod a b x y)(pi_code h g xs ys)).
Proof.
 pose(left:=ap(ap(sort a)(sort b))x).
 assert(P:derives G(Le x left))by(unfold left;parent).
 pose(c:=Add left y).
 assert(L:derives G(Le left c))by(apply ArithmeticAdditionCancellation.extend_right).
 assert(R:derives G(Le y c))by(apply ArithmeticDigitBounds.extend_left).
 pose(p:=grow _ _ _ _ (transitive _ _ _ _ P L) A).
 pose(q:=grow _ _ _ _ R B).
 pose(m:=tags G a b x).
 pose(hh:=grow _ _ _ _ (transitive _ _ _ _ (and_left _ _ _ m)L)H).
 pose(gg:=grow _ _ _ _ (transitive _ _ _ _ (and_right _ _ _ m)L)K).
 eapply grow with(x:=steps 20 c);[apply ErasureStorage.surplus|].
 unfold TypingProgram.lam,TypingProgram.dummy,TypingProgram.sort in T;unfold_codes;build.
Qed.
Print Assumptions product.

(** The square bound distributes over the physical list of fields in a
    six-rule certificate. Repeated squaring for an object-language number
    of binders stays below a single double exponential in that number. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticExponentLaws
 ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Inductive fields G : list term -> list term -> Type :=
| empty : fields G [] []
| extend x y xs ys : derives G (Le y (sq x)) -> fields G xs ys -> fields G (x::xs) (y::ys).
Lemma list_price G xs ys (parts:fields G xs ys):derives G(Le(codes ys)(sq(codes xs))).
Proof. induction parts;[apply ArithmeticPairSquaring.lower|apply ArithmeticPairSquaring.changed_tag;assumption]. Qed.
Theorem node_price G tag xs ys (parts:fields G xs ys):
 derives G(Le(node tag ys)(sq(node tag xs))).
Proof. apply ArithmeticPairSquaring.unary_bound,list_price,parts. Qed.
Definition allowance original crossed:=Exp(Exp(Add original crossed)).
Lemma initial G q:derives G(Le q(allowance q Zero)).
Proof. unfold allowance;eapply right_equality;[apply exponential,exponential,symmetry,arithmetic,addition_zero|].
 exact(ArithmeticTermTowerBounds.increasing 2 G q). Qed.
Theorem crossing G q j p p' (prior:derives G(Le p(allowance q j)))(price:derives G(Le p'(sq p))):
 derives G(Le p'(allowance q(Succ j))).
Proof.
 unfold allowance in *;eapply transitive;[exact price|].
 eapply transitive;[apply ArithmeticPairSquaring.monotone;exact prior|].
 eapply right_equality;[|apply reflexive];eapply transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential;eapply transitivity;[apply symmetry,arithmetic,exponent_successor|].
 apply exponential,symmetry,arithmetic,addition_successor.
Qed.
Theorem ceiling G q j b (qfit:derives G(Le q b))(jfit:derives G(Le j b)):
 derives G(Le(allowance q j)(allowance b b)).
Proof. unfold allowance;apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.monotone,ArithmeticAdditionOrder.monotone;assumption. Qed.
Print Assumptions node_price.
Print Assumptions crossing.
Print Assumptions ceiling.

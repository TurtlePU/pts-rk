(** A degree pass spends one input syntax node per constructor. A firing
    multiplies the masses of the two disjoint child results. Therefore an
    exponential in the old node count pays for every local reconstruction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ElementaryArithmeticSyntax ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws
 ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticSubstitutionNodes ArithmeticSubstitutionNodesSyntax
 ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticTermNodesBounds ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticTermNodesSyntax ArithmeticShiftNodesSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation nodes:=ArithmeticTermNodesProgram.fact.
Local Abbreviation sizes:=ArithmeticTermNodesProgram.model.
Local Abbreviation entry:=ArithmeticBoundedTermNodes.entry.
Local Abbreviation one:=(Succ Zero).
Definition parent i j:=Succ(Add i j).
Lemma joined G i j x y (left:derives G(Le x(Exp i)))(right:derives G(Le y(Exp j))):
 derives G(Le(Mul x y)(Exp(Add i j))).
Proof. eapply right_equality;[apply symmetry,ArithmeticExponentLaws.sum|apply ArithmeticProductComparison.monotone;assumption]. Qed.
Lemma doubled G i j:derives G(Eq(Exp(parent i j))(Add(Exp(Add i j))(Exp(Add i j)))).
Proof. apply arithmetic,exponent_successor. Qed.
Lemma keep G i j x y (positive:derives G(Le one j))(left:derives G(Le x(Exp i)))(right:derives G(Le y(Exp j))):
 derives G(Le(Succ(Add x y))(Exp(parent i j))).
Proof.
 eapply right_equality;[apply symmetry,doubled|]. eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticAdditionOrder.monotone.
 - assert (u:derives G(Le(Succ Zero)(Exp i))) by apply ArithmeticDigitBounds.positive.
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,left|].
   eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,u|].
   eapply left_equality;[apply arithmetic,exponent_successor|].
   apply ArithmeticExponentLaws.monotone. eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
   apply ArithmeticAdditionOrder.right_monotone,positive.
 - eapply transitive;[exact right|apply ArithmeticExponentLaws.monotone,ArithmeticDigitBounds.extend_left].
Qed.
Lemma retain G C H i a (P:derives G(nodes C H a i)):derives G(entry C H(Exp i)a).
Proof. eapply ArithmeticBoundedTermNodes.introduce;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|exact P]. Qed.
Lemma fire G W R C H i j k u b y s v (raw:derives G(model W R(Succ W)))(num:derives G(sizes C H))
 (space:derives G(ArithmeticSubstitutionNodesSyntax.capacity W C(Exp(Add i j))))
 (left:derives G(Le s(Exp i)))(right:derives G(Le v(Exp j)))
 (body:derives G(nodes C H b s))(argument:derives G(nodes C H u v))
 (cut:derives G(fact R(Succ W)Substitute[k;u;b;y])):
 derives G(entry C H(Exp(parent i j))y).
Proof.
 pose proof(joined _ _ _ _ _ left right) as ample.
 eapply ArithmeticBoundedTermNodes.enlarge;[|exact(ArithmeticSubstitutionNodes.bounded _ _ _ _ _ _ _ _ _ _ _ _ raw num space body argument cut ample)].
 eapply transitive;[exact ample|apply ArithmeticExponentLaws.monotone,successor_right,reflexive].
Qed.
Lemma node G C H i j kind a b s v (num:derives G(sizes C H))(positive:derives G(Le one j))
 (left:derives G(Le s(Exp i)))(right:derives G(Le v(Exp j)))
 (first:derives G(nodes C H a s))(second:derives G(nodes C H b v))
 (space:derives G(Le(ArithmeticTermNodesProgram.query (binary(ArithmeticBinaryConstructors.tag kind)a b)(Exp(parent i j)))C)):
 derives G(entry C H(Exp(parent i j))(binary(ArithmeticBinaryConstructors.tag kind)a b)).
Proof.
 pose proof(keep _ _ _ _ _ positive left right) as bound.
 eapply ArithmeticBoundedTermNodes.introduce;[exact bound|].
 eapply ArithmeticTermNodesProgram.node;[exact num|exact first|exact second|].
 eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact bound]|exact space].
Qed.
Print Assumptions fire.
Print Assumptions node.

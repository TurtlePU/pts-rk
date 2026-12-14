(** Literal inversions for the two leaves and three binary nodes. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require Import Untagged UntaggedView UntaggedFunction.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Definition mode_shape q:=match q with PiNode=>pi|LamNode=>DegreeProgram.lambda|AppNode=>app end.
Definition env2 x y i:=nth i[x;y]Zero.
Lemma literal_leaf G V H (b:bool) x y (M:derives G(table V H))(P:derives G(row V H(unary(if b then TVar else TSort)x)y)):
 derives G(Eq(unary(if b then TVar else TSort)x)y).
Proof.
 destruct b.
 all:first[eapply(at_form _ _ _ index(env2 x Zero) _ _ M P)|eapply(at_form _ _ _ universe(env2 x Zero) _ _ M P)];
 intros J f a mv input output _;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;
 exact(ArithmeticEquality.transitivity _ _ _ _ (symmetry _ _ _ input)output).
Qed.
Lemma binary_node G V H q x y z Z (M:derives G(table V H))(P:derives G(row V H(binary(tag q)x y)z))
 (use:forall J f u v,mv G J f->derives J(row(rn f V)(rn f H)(rn f x)u)->derives J(row(rn f V)(rn f H)(rn f y)v)->
   derives J(Eq(Untagged.target(mode_shape q)u v)(rn f z))->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(shape:form(mode_shape q)x y=binary(tag q)x y)by(destruct q;reflexivity).
 rewrite <-shape in P;eapply(at_form _ _ _ (mode_shape q)(env2 x y) _ _ M P);intros J f a m input output C.
 apply(use J f (a 2)(a 3) m).
 - eapply same_input;[|exact(C 0 Code [a 0;a 2] ltac:(destruct q;reflexivity))].
   destruct q;eapply binary_first;exact input.
 - eapply same_input;[|exact(C 1 Code [a 1;a 3] ltac:(destruct q;reflexivity))].
   destruct q;eapply binary_second;exact input.
 - destruct q;exact output.
Qed.
Print Assumptions literal_leaf.
Print Assumptions binary_node.

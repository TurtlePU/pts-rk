(** The selected variable uses the identical translated replacement.
    Both free-variable clauses preserve their original numeral proofs. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptSourceCoherence Require Import UntaggedNodes UntaggedFunction SubstituteView SubstituteState SubstituteNodes.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionConstructors ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation M0:=models.
Theorem literal G e i a v t z (is_leaf:match i with fork _=>False|_=>True end)(F:derives G(M0 e))
 (H:derives G(input e(a 0)(a 1)(source i a)(dest i a)v t z))(P:parts G(e 1)(e 2)i a):
 derives G(output e(a 0)v t z).
Proof.
 pose(O:=and_left _ _ _ H);pose(U:=and_left _ _ _ (and_right _ _ _ H)).
 pose(J:=and_right _ _ _ (and_right _ _ _ H));pose(B:=and_left _ _ _ J).
 pose(Y:=and_left _ _ _ (and_right _ _ _ J));pose(C:=and_right _ _ _ (and_right _ _ _ J)).
 assert(M:derives G(Untagged.table(UntaggedRows.width(e 1))(e 3)))by(get_field F).
 assert(R:derives G(model(e 6)(e 7)(Succ(e 6))))by(get_field F).
 pose(K:=fits _ e _ (Payment.within _ _ _ _ _ 0 O));pose(V:=Payment.within _ _ _ _ _ 1 U).
 pose(fee:=room _ _ F).
 destruct i as [b| | |q];[| | |contradiction].
 - destruct P as [num guard].
   pose(E:=literal_leaf _ _ _ b _ _ M B);pose(E':=literal_leaf _ _ _ b _ _ M Y).
   eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact E|exact E'|].
   pose(price:=fits _ e _ (Payment.within _ _ _ _ _ 2 O)).
   exact(ArithmeticSubstitutionConstructors.copy G b _ _ (a 0)v(a 2)(a 3)R C (SubstituteState.copy _ _ _ _ F num)
     guard(address _ _ _ _ _ _ _ K V price price fee)).
 - pose(E:=literal_leaf _ _ _ true _ _ M B).
   pose(E':=unique _ _ _ _ _ _ _ _ M M U Y).
   eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact E|exact E'|].
   pose(price:=fits _ e _ (Payment.within _ _ _ _ _ 2 O)).
   exact(ArithmeticSubstitutionConstructors.selected G _ _ (a 0)v(a 2)R C (SubstituteState.copy _ _ _ _ F P)
     (address _ _ _ _ _ _ _ K V price V fee)).
 - destruct P as [[num pred]guard].
   pose(E:=literal_leaf _ _ _ true _ _ M B);pose(E':=literal_leaf _ _ _ true _ _ M Y).
   eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact E|exact E'|].
   pose(l:=fits _ e _ (Payment.within _ _ _ _ _ 2 O));pose(r:=fits _ e _ (Payment.within _ _ _ _ _ 3 O)).
   exact(ArithmeticSubstitutionConstructors.above G _ _ (a 0)v(a 2)(a 4)(a 3)R C
    (SubstituteState.copy _ _ _ _ F num)(SubstituteState.copy _ _ _ _ F pred)guard(address _ _ _ _ _ _ _ K V l r fee)).
Qed.
Print Assumptions literal.

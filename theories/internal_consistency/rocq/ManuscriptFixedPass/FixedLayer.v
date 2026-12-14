(** One layer of original models serves all recursive calls. A completed
    row is returned to the input carrier by its two physical output codes. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ElementaryArithmeticSyntax
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticScopePolynomialRecovery
 ArithmeticScopeCarrier ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace Layers
 PassRows Packets PassStep PassCost.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition receiver A:=ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit A).
Definition base G A:derives G(Le A(receiver A)).
Proof. apply ArithmeticScopeCarrier.carrier_bound,ArithmeticAdditionCancellation.extend_right. Qed.
Definition carriers A R S T H (i:nat):=let B:=receiver A in let D:=Workspace.next B in
 nth i [Workspace.price D;H;D;R;B;S;Workspace.middle B;T;D;R] Zero.
Theorem fixed G A R S T H
 (service:derives G(old(Workspace.next(receiver A))R))
 (inputs:derives G(old(receiver A)S))
 (sub:derives G(old(Workspace.middle(receiver A))T))
 (pass:derives G(table(Workspace.price(Workspace.next(receiver A)))(Workspace.next(receiver A))R H)):
 layer G(carriers A R S T H).
Proof.
 constructor;cbn [carriers nth];first [assumption|apply reflexive|apply successor_room_at|
 apply raw_room|apply scoped_room|apply priced].
Qed.
Theorem return_outputs G p A n d s h x y c (models:layer G p)
 (capacity:derives G(Le(receiver A)(p 4)))(depth:derives G(Le n A))
 (source:derives G(Le s(p 4)))(first:derives G(Le x A))(second:derives G(Le y A))
 (row:derives G(DegreeProgram.pass(p 0)(p 1)d s h x y c))
 (X:derives G(sc(p 8)(p 9)n x))(Y:derives G(sc(p 8)(p 9)n y)):
 derives G(prior_result p n d s h).
Proof.
 apply pack with(x:=x)(y:=y)(c:=c);[exact row| | |].
 - exact(ArithmeticScopePolynomialRecovery.from_fields G (p 8)(p 9)(p 4)(p 5) A n x
         (destination models)(previous models)capacity X depth first).
 - exact(ArithmeticScopePolynomialRecovery.from_fields G (p 8)(p 9)(p 4)(p 5) A n y
         (destination models)(previous models)capacity Y depth second).
 - eapply transitive;[exact(PassCost.contraction_bound _ _ _ _ _ _ _ _ _ _ _ (pass_model models) row)|exact source].
Qed.
Print Assumptions fixed.
Print Assumptions return_outputs.

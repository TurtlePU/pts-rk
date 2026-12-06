(** Open the already shifted abstract codomain from erase_pi with one
    native beta. Its annotated body, ordinary scopes, substitution and
    signed certificate are constructed from the actual product view. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From AgreementIntegration Require Import AgreementProductView AgreementProductSelectors AgreementErasedScope AgreementSelectorScope
 AgreementSelectorPath AgreementOpenAbstraction AgreementProjectedRows AgreementSymbolicProjection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition variable_address G p n a b A B L v (h:supply G p)(P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v):
 derives G(Le(invoke Scope[Succ n;fresh])(p 4)).
Proof.
 pose(regs:=AgreementProductSelectors.bounded_slots _ _ _ _ _ _ _ _ _ _ _ _ P).
 exact(AgreementSelectorScope.head G (p 4)(Add(p 0)(p 2)) _ regs (allocate _ _ h) (Succ(Var 0))fresh ltac:(vm_compute;lia)).
Qed.
Definition endpoint G p n a b A B L v (h:supply G p)(P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v):
 derives G(witness(p 9)(p 10)(Succ n)(ap(v 12)fresh)(v 10)).
Proof.
 pose(cost:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ (ArithmeticAdditionCancellation.extend_right G (p 0)(p 2))) (allocate _ _ h)).
 pose(cod:=AgreementErasedScope.scope _ _ _ _ _ _ _ (source _ _ h)(original _ _ h)(small _ _ h)(include_small _ _ h)cost(digits _ _ h)
 _ _ _ (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ P)).
 pose(lam:=AgreementProductSelectors.abs_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ P (small _ _ h)(allocate _ _ h)(digits _ _ h)cod).
 pose(regs:=AgreementProductSelectors.bounded_slots _ _ _ _ _ _ _ _ _ _ _ _ P).
 pose(addr:=AgreementSelectorScope.head G (p 4)(Add(p 0)(p 2)) _ regs (allocate _ _ h)).
 eapply(open_at _ _ _ _ _ _ _ _ _ _ (small _ _ h)(large _ _ h)(compared _ _ h)(include_large _ _ h)(substitution _ _ h)).
 - exact(transitive _ _ _ _ (tiers _ _ 2 11 ltac:(lia))(evaluation _ _ h)).
 - exact(natural_row _ 5 _ _ (small _ _ h)(digits _ _ h)0 ltac:(vm_compute;lia)).
 - exact(addr (Succ(Var 0))fresh ltac:(vm_compute;lia)).
 - exact(addr (Succ(Var 0))(Var 4)ltac:(vm_compute;lia)).
 - exact lam.
 - exact(AgreementProductSelectors.sy _ _ _ _ _ _ _ _ _ _ _ _ _ _ P (original _ _ h)(small _ _ h)(include_small _ _ h)).
Qed.
Print Assumptions endpoint.

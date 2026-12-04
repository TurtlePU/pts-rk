(** Priced beta in the installed equation clauses. A scope at the source
    supplies both annotated children. Substitution is constructed in the
    larger original table, including for the exposed five-field pi body. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticBinaryConstructors ArithmeticScopeViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSelectorEvaluation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation price:=Workspace.price.
Local Abbreviation slots xs:=(fun i=>nth i xs Zero).
Definition ticket A b u:=unary SContract(pair_term A(pair_term b u)).
Definition field G W R op xs i (h:derives G(fact R(Succ W)op xs)):derives G(Le(nth i xs Zero)W):=
 ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ i h).
Definition contract_row G V W R K n A b u x (M:derives G(TypingProgram.model V R(Succ W)K))
 (room:derives G(Le(price W)V))(sa:derives G(scope R W n A))(sb:derives G(scope R W(Succ n)b))
 (su:derives G(scope R W n u))(sx:derives G(sub R W Zero u b x)):
 EquationStorage.written G V K(price W) contract (slots[n;A;b;u;x]).
Proof.
 apply(EquationStorage.store G V R (Succ W) K W contract (slots[n;A;b;u;x]) M);[|exact room|apply eq_reflexivity|].
 - unfold scope in sa,sb,su;unfold sub in sx;intros [|[|[|[|[|[|j]]]]]];cbn [nth];first[exact(field _ _ _ _ _ 0 sa)|exact(field _ _ _ _ _ 1 sa)|
   exact(field _ _ _ _ _ 1 sb)|exact(field _ _ _ _ _ 1 su)|exact(field _ _ _ _ _ 3 sx)|apply zero].
 - exact(and_intro _ _ _ sa (and_intro _ _ _ sb (and_intro _ _ _ su (and_intro _ _ _ sx (eq_reflexivity _ _))))).
Qed.
Definition beta G B S W R V K n A b u x (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))
 (M:derives G(TypingProgram.model V R(Succ W)K))(le:derives G(Le B W))
 (sub_room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(room:derives G(Le(price W)V))
 (src:derives G(scope S B n(lam A b)))(arg:derives G(scope S B n u))(value:determines G R W Zero u b x):
 EquationStorage.written G V K(price W) contract (slots[n;A;b;u;x]).
Proof.
 pose(c:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode B S n A b small src).
 pose(body:=and_right _ _ _ c).
 eapply contract_row;[exact M|exact room| | | |exact(install _ _ _ _ _ _ _ _ _ small large sub_room arg body value)].
 all:eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ le small large);first[exact(and_left _ _ _ c)|exact body|exact arg].
Qed.
Theorem tuple_open G B S W R V K n a b xs ys x y k
 (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))(M:derives G(TypingProgram.model V R(Succ W)K))
 (le:derives G(Le B W))(sub_room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(room:derives G(Le(price W)V))
 (base:derives G(Le(scope_width 1)W))(src:derives G(scope S B n(pi_code a b xs ys)))(arg:derives G(scope S B n k))
 (X:derives G(lift R W x xs))(Y:derives G(lift R W y ys)):
 EquationStorage.written G V K(price W) contract (slots[n;dummy;pi_body a b xs ys;k;spine k(sort(nc 0))(sort a)(sort b)x y]).
Proof.
 apply(beta _ _ _ _ _ _ _ _ _ _ _ _ small large M le sub_room room src arg).
 apply open_body;[exact large|exact(natural_row G 1 W R large base 0 ltac:(vm_compute;lia))|exact X|exact Y].
Qed.
Print Assumptions tuple_open.

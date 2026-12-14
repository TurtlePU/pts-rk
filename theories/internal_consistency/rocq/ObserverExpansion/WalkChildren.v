From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkNodes.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationCases ObservationProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Local Abbreviation rn:=rename_term.
Local Ltac prem n op fs:=lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?r ?R ?m ?H ?w ?call=>
 exact(recursive_premise _ r R m H w call n op fs ltac:(cbn;lia) eq_refl (here _ _)) end end.
Theorem step G z k a E u b y q d i xs ds (M:reserve G z)(I:derives G(past z d))
 (O:derives G(source z Children[a;E;y;q;d]))(C:derives G(raw z Substitute[k;u;b;y]))(S0:derives G(start z i d xs ds)):
 derives G(result z false k b q d i xs ds).
Proof. eapply(ObservationCases.cases_for _ _ args_group);[component M|exact O|].
 cbn [ObservationCases.args branches];repeat split;unfold branch.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?ctx) _=>
 pose(mv:=Rows.under_block n ctx v mat);lazymatch mat with matrix ?r ?R ?m ?H ?w (invoke Children ?us)=>
 let ts:=head_fields r in
 pose proof(argument _ r R m H w Children ts us 3 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eqQ;
 pose proof(argument _ r R m H w Children ts us 4 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eqD end end.
 all:unfold ArithmeticQuantifierBlocks.raise;walk_rewrite;eapply result_q;[exact eqQ|eapply result_d;[exact eqD|]].
 - eapply empty;[move_walk mv M|eapply start_d;[apply symmetry;exact eqD|move_walk mv S0]|
 exact(mv _ (original_field _ _ _ _ 0 M C))|exact(mv _ (original_field _ _ _ _ 2 M C))].
 - pose(f:=fun j:nat=>7+j);pose(z':=CostProgram.act f z).
   assert(md:reserve _ z') by (move_walk mv M).
   match type of md with reserve ?J _=>
   assert(h:derives J(source z' Tree[Var 0;Var 1;Var 2;Var 3;Var 5])) by prem 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5];
   assert(t:derives J(source z' Children[Var 0;Var 1;Var 2;Var 4;Var 6])) by prem 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6];
   assert(c:derives J(raw z' Substitute[rn f k;rn f u;rn f b;Var 2])) end.
   { eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f k;rn f u;rn f b;rn f y]);[|move_walk mv C].
     repeat split;first[apply eq_reflexivity|apply symmetry;read_field 2|exact tt]. }
   eapply(child_trans _ z' false _ _ (rn f b)(rn f b) _ _ (rn f u) _ _ (Var 4)(Var 3)(Var 5)(Var 6));
    [exact md|move_walk mv I|exact eqD|eapply start_d;[apply symmetry;exact eqD|move_walk mv S0]|exact t|exact h|exact c|exact c|].
   cbn [Rows.fits];repeat split;first[exact tt|exact(original_field _ _ _ _ 0 md c)|exact(original_field _ _ _ _ 2 md c)|
   exact(old_field _ _ _ _ 3 md h)|exact(old_field _ _ _ _ 3 md t)|exact(old_field _ _ _ _ 4 md h)|exact(old_field _ _ _ _ 4 md t)].
Qed.
Print Assumptions step.

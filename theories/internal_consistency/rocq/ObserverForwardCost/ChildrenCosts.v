(** Finite child lists at the same subject recurse on both strict witness components. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticPairDeductions ArithmeticPairSquaring ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticRelativeHornCases
 ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticRelativeHornArguments ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftNodes.
From ObserverSubstitution Require Import ForwardBank CutInduction.
From ObserverContraction Require Import Canonical.
From ObserverForwardCost Require Import CostLinks Bank Induction JoinMeasured Fields LeafCosts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Ltac prem i op fields:=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?r ?R ?m ?H ?w ?call=>
 exact (recursive_premise _ r R m H w call i op fields ltac:(cbn;lia) eq_refl (here _ _)) end end.
Theorem step G P k a E F u b y q d (M:derives G (ready P)) (I:derives G (prior P d))
 (O:derives G (old P Children [a;E;b;q;d])) (C:derives G (rawf P Substitute [k;u;b;y]))
 (Alg:derives G (aligned P k a E F u)):
 derives G (rebuilt P false a F y q d).
Proof.
 pose proof (and_left _ _ _ M) as m. pose proof (reserve _ _ false _ _ _ _ _ _ _ _ _ M O C Alg) as pay.
 eapply (ObservationCases.cases_for _ _ args_group);[component m|exact O|]. cbn [args branches];repeat split;unfold branch.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?ctx) _=>
 pose (mv:=enter ctx n v mat);lazymatch mat with matrix ?r ?R ?m0 ?H ?w (invoke Children ?us)=>
 let ts:=head_fields r in
 pose proof (argument _ r R m0 H w Children ts us 3 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eq_q;
 pose proof (argument _ r R m0 H w Children ts us 4 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eq_d end end.
 all:unfold ArithmeticQuantifierBlocks.raise;output;carry mv m;carry mv M;carry mv pay;
 pose proof (price_for_q _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq_q) pay) as p1;
 pose proof (price_for_d _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq_d) p1) as p2;
 eapply rebuilt_q;[exact eq_q|eapply rebuilt_d;[exact eq_d|]].
 - eapply (save _ _ false _ _ _ _ _ (atom GEmpty));[apply seed;component p2|apply CostLinks.identity;exact (and_right _ _ _ (and_right _ _ _ (financing _ _ M)))|].
   eapply write_nil;[exact m|eapply (spend _ _ false);[exact m|exact p2|apply seed;component p2]].
 - carry mv I;carry mv C;carry mv Alg. eapply JoinMeasured.cons;[exact M|exact p2| |].
   + eapply child;[exact m|exact I|eapply right_equality;[exact eq_d|apply ArithmeticPairDeductions.left_bound]| |exact C|exact Alg].
     eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 3;Var 5]);[|prem 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]].
     repeat split;first [read_field 0|read_field 1|read_field 2|apply eq_reflexivity|exact tt].
   + eapply child;[exact m|exact I|eapply right_equality;[exact eq_d|apply ArithmeticPairDeductions.right_bound]| |exact C|exact Alg].
     eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 4;Var 6]);[|prem 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]].
     repeat split;first [read_field 0|read_field 1|read_field 2|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions step.

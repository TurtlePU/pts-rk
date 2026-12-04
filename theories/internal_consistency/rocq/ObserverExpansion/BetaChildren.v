(** Finite child lists at the same subject recurse on both strict witness components. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticPairDeductions ArithmeticPairSquaring ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticRelativeHornCases
 ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticRelativeHornArguments ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftNodes.
From ObserverExpansion Require Import BetaInduction BetaJoin BetaCanonical.
From ObserverExpansion Require Domain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Ltac prem i op fields:=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?r ?R ?m ?H ?w ?call=>
 exact (recursive_premise _ r R m H w call i op fields ltac:(cbn;lia) eq_refl (here _ _)) end end.
Local Ltac domain_field fields:=
 lazymatch goal with |-derives (?mat::?ctx) _=>lazymatch mat with matrix ?r ?R ?m ?H ?w (invoke Context ?us)=>
 pose proof (argument _ r R m H w Context fields us 0 eq_refl (here ctx mat)) as eq0;exact eq0 end end.
Lemma split_cons G P q xs (M:derives G (models P)) (Q:derives G (new P Context [pair_term q xs])):
 derives G (And (new P Scope [q]) (new P Context [xs])).
Proof. eapply (ObservationCases.cases_for _ _ Domain.selected);[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))|exact Q|].
 cbn [branches];repeat split;unfold branch.
 - apply false_elim;eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty) ltac:(cbn;lia));apply symmetry;domain_field ([atom GEmpty]).
 - unfold ArithmeticQuantifierBlocks.raise,new;cbn [rename_formula];rewrite !fact_rename;cbn [map];apply and_intro.
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0]);[split;[eapply ArithmeticPairDeductions.first;domain_field ([pair_term (Var 0) (Var 1)])|exact tt]|prem 0 Scope [Var 0]].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1]);[split;[eapply ArithmeticPairDeductions.second;domain_field ([pair_term (Var 0) (Var 1)])|exact tt]|prem 1 Context [Var 1]].
Qed.
Theorem step G P k a E F u b y q d (M:derives G (ready P)) (I:derives G (prior P d))
 (O:derives G (old P Children [a;E;y;q;d])) (C:derives G (rawf P Substitute [k;u;b;y]))
 (Alg:derives G (aligned P k a E F u)) (Q:derives G (formed P false q)):
 derives G (rebuilt P false a F b q d).
Proof.
 pose proof (and_left _ _ _ M) as m. pose proof (reserve _ _ false _ _ _ _ _ _ _ _ _ M O C Alg) as pay.
 eapply (ObservationCases.cases_for _ _ args_group);[component m|exact O|]. cbn [args branches];repeat split;unfold branch.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?ctx) _=>
 pose (mv:=enter ctx n v mat);lazymatch mat with matrix ?r ?R ?m0 ?H ?w (invoke Children ?us)=>
 let ts:=head_fields r in
 pose proof (argument _ r R m0 H w Children ts us 3 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eq_q;
 pose proof (argument _ r R m0 H w Children ts us 4 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eq_d end end.
 all:unfold ArithmeticQuantifierBlocks.raise;output;carry mv m;carry mv pay;
 pose proof (price_for_q _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq_q) pay) as p1;
 pose proof (price_for_d _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq_d) p1) as p2;
 eapply rebuilt_q;[exact eq_q|eapply rebuilt_d;[exact eq_d|]].
 - match goal with |-derives ?J _=>pose (bound:=ArithmeticPairSquaring.lower J (atom GEmpty)) end.
   eapply save;[exact bound|eapply write_nil;[exact m|exact (spend _ _ _ _ _ _ _ _ _ p2 bound)]].
 - carry mv Q;carry mv I;carry mv C;carry mv Alg.
   match goal with |-derives ?J _=>assert (domain:derives J (new (map_terms (rn (fun i=>7+i)) P) Context [pair_term (Var 3) (Var 4)])) end.
   { eapply (ArithmeticFactTransport.transport _ _ _ _ [rn (fun i=>7+i) q]);[split;[apply symmetry;exact eq_q|exact tt]|exact Q]. }
   pose (types:=split_cons _ _ _ _ m domain).
   eapply BetaJoin.cons;[exact m|exact p2| |].
   + eapply child;[exact m|exact I|eapply right_equality;[exact eq_d|apply ArithmeticPairDeductions.left_bound]| |exact C|exact Alg|exact (and_left _ _ _ types)].
     eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 3;Var 5]);[|prem 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]].
     repeat split;first [read_field 0|read_field 1|read_field 2|apply eq_reflexivity|exact tt].
   + eapply child;[exact m|exact I|eapply right_equality;[exact eq_d|apply ArithmeticPairDeductions.right_bound]| |exact C|exact Alg|exact (and_right _ _ _ types)].
     eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 4;Var 6]);[|prem 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]].
     repeat split;first [read_field 0|read_field 1|read_field 2|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions step.

(** Expose the physical head and tail of an observed argument list, with
    both child facts transported to the actual selector, environment and term. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Import Rows Domain.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticLogicalDeductions ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation nilcode:=(atom GEmpty).
Lemma split_args G V R m H a E u xs ds Z (M:derives G(ObservationProgram.model V R m H))
 (D:derives G(fact H (Succ V) Children [a;E;u;xs;ds]))
 (end0:forall J f,extends G J f -> derives J(Eq nilcode(rn f xs)) -> derives J(Eq nilcode(rn f ds)) -> derives J(rename_formula f Z))
 (next:forall J f q tail d more,extends G J f -> derives J(Eq(pair_term q tail)(rn f xs)) ->
  derives J(Eq(pair_term d more)(rn f ds)) -> derives J(observes (rn f V)(rn f H)(rn f a)(rn f E)(rn f u)q d) ->
  derives J(fact (rn f H)(Succ(rn f V)) Children [rn f a;rn f E;rn f u;tail;more]) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(ObservationCases.cases_for _ _ ObservationCases.args_group);[exact M|exact D|].
 cbn [ObservationCases.args branches];repeat split;unfold branch.
 - eapply end0;[apply Rows.under_block|ObservationCases.read_field 3|ObservationCases.read_field 4].
 - eapply (next _ (fun i=>7+i) (Var 3)(Var 4)(Var 5)(Var 6));[apply Rows.under_block|ObservationCases.read_field 3|ObservationCases.read_field 4| |].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 3;Var 5]).
     * repeat split;first [ObservationCases.read_field 0|ObservationCases.read_field 1|ObservationCases.read_field 2|apply eq_reflexivity|exact tt].
     * eapply (recursive_premise _ args_cons R m H (Succ V)(invoke Children[a;E;u;xs;ds]) 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 5]);
       [cbn;lia|reflexivity|apply here].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;Var 4;Var 6]).
     * repeat split;first [ObservationCases.read_field 0|ObservationCases.read_field 1|ObservationCases.read_field 2|apply eq_reflexivity|exact tt].
     * eapply (recursive_premise _ args_cons R m H (Succ V)(invoke Children[a;E;u;xs;ds]) 1 Children [Var 0;Var 1;Var 2;Var 4;Var 6]);
       [cbn;lia|reflexivity|apply here].
Qed.
Print Assumptions split_args.

Lemma domain_parts G V R m H q xs (M:derives G(ObservationProgram.model V R m H))
 (P:derives G(fact H (Succ V) Context[pair_term q xs])):
 derives G(And (fact H(Succ V) Scope[q])(fact H(Succ V) Context[xs])).
Proof.
 eapply Domain.split_domain;[exact M|exact P| |].
 - intros J f mv eq;rewrite ArithmeticCallSyntax.pair_rename in eq.
   apply false_elim;eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty) ltac:(cbn;lia));
     apply ArithmeticEquality.ArithmeticEquality.symmetry;exact eq.
 - intros J f h t mv eq formed tail;rewrite ArithmeticCallSyntax.pair_rename in eq.
   cbn [rename_formula];rewrite !fact_rename;cbn [map];apply and_intro.
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [h]);[split;[eapply ArithmeticPairDeductions.first;exact eq|exact tt]|exact formed].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [t]);[split;[eapply ArithmeticPairDeductions.second;exact eq|exact tt]|exact tail].
Qed.

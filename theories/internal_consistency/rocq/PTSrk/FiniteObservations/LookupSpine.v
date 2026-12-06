(** Single-frame equations for a finite observation environment in the
    original GExtend representation. The head query pays for the new row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticHornProofs
 ArithmeticClauseFormula ArithmeticFactTransport ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks ArithmeticDomainDeductions ArithmeticScopeConstructors ArithmeticCallSyntax
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticLocalAssignments ArithmeticHornInstanceSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation cell := (binary GExtend).

Definition tail_bound G E xs i q : derives G
 (Le (invoke Lookup [E;i;q]) (invoke Lookup [cell E xs;Succ i;q])).
Proof.
  unfold invoke; cbn [tuple_term]; repeat apply ArithmeticStructuralCallBounds.pair_monotone;
    auto using reflexive,successor_right,forget_successor,first_bound.
Defined.

Definition push_newest G V R m H E xs q (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Maximum [xs;q]))
 (Pay : derives G (Le (invoke Lookup [cell E xs;Zero;q]) V)) :
 derives G (fact H (Succ V) Lookup [cell E xs;Zero;q]).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G ObservationProgram.program lookup_first 6 V R m H (Succ V)
    (fun i => match i with 0=>xs |1=>E |_=>q end));
    [reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone,Pay].
  - pose proof (call_field G Lookup [cell E xs;Zero;q] 0) as B.
    intros [|[|i]] _. all: eapply transitive; [|exact Pay].
    + eapply transitive; [apply forget_successor,second_bound|exact B].
    + eapply transitive; [apply forget_successor,first_bound|exact B].
    + exact (call_field G Lookup [cell E xs;Zero;q] 2).
  - change (derives G (And (inst (invoke Maximum [xs;q]) (ArithmeticHornInstanceSyntax.predicate H (Succ V))) (Eq Zero Zero))).
    rewrite ArithmeticHornInstanceSyntax.predicate_inst; apply and_intro; [exact L|apply eq_reflexivity].
Defined.

Definition push_old G V R m H E xs i q (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Lookup [E;i;q]))
 (Pay : derives G (Le (invoke Lookup [cell E xs;Succ i;q]) V)) :
 derives G (fact H (Succ V) Lookup [cell E xs;Succ i;q]).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G ObservationProgram.program lookup_next 7 V R m H (Succ V)
    (fun z => match z with 0=>xs |1=>E |2=>i |_=>q end));
    [reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone,Pay].
  - pose proof (call_field G Lookup [cell E xs;Succ i;q] 0) as B.
    intros [|[|[|z]]] _. all: eapply transitive; [|exact Pay].
    + eapply transitive; [apply forget_successor,second_bound|exact B].
    + eapply transitive; [apply forget_successor,first_bound|exact B].
    + eapply transitive; [apply successor_right,reflexive|exact (call_field G Lookup [cell E xs;Succ i;q] 1)].
    + exact (call_field G Lookup [cell E xs;Succ i;q] 2).
  - change (derives G (And (inst (invoke Lookup [E;i;q]) (ArithmeticHornInstanceSyntax.predicate H (Succ V))) (Eq Zero Zero))).
    rewrite ArithmeticHornInstanceSyntax.predicate_inst; apply and_intro; [exact L|apply eq_reflexivity].
Defined.

Definition pop_old G V R m H E xs i q (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Lookup [cell E xs;Succ i;q])) :
 derives G (fact H (Succ V) Lookup [E;i;q]).
Proof.
  eapply (cases_for _ _ lookup_group); [exact M|exact L|].
  cbn [branches]; split; [|split; [|exact tt]]; unfold branch,raise; rewrite fact_rename; cbn [map].
  - apply false_elim; eapply imp_elim; [apply arithmetic,successor_nonzero|apply symmetry;read_field 1].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 2;Var 3]).
    + split; [eapply binary_first;read_field 0|]. split.
      * eapply imp_elim; [apply arithmetic,successor_injective|read_field 1].
      * split; [read_field 2|exact tt].
    + eapply (recursive_premise _ lookup_next R m H (Succ V) (invoke Lookup [cell E xs;Succ i;q])
        0 Lookup [Var 1;Var 2;Var 3]); [cbn;lia|reflexivity|apply here].
Defined.

Print Assumptions push_old.
Print Assumptions pop_old.

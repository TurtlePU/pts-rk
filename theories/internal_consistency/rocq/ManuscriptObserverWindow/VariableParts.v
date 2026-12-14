(** The actual raw Natural row and the matching environment lookup at the
    same index, recovered from a checked variable observation. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import RowInduction.
From ObserverExpansion Require Rows.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticPairDeductions ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation row V H:=(fact H(Succ V)).
Lemma view G V H R m a E j q d Z (O:derives G(ObservationProgram.model V R m H))
 (P:derives G(observes V H a E(unary TVar j)q d))
 (use:forall J f i,Rows.extends G J f -> derives J(row(rn f V)(rn f H) Lookup[rn f E;i;rn f q]) ->
    derives J(fact(rn f R)(rn f m) Natural[rn f j;i])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ObservationProgram.inversion;[exact O|exact P|]. cbn[heads branches];repeat split;unfold branch.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|ObservationCases.read_field 2];discriminate].
 apply(use _ _ (Var 4)(Rows.under_block _ _ _ _)).
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 4;Var 3]);[repeat split;first[ObservationCases.read_field 1|ObservationCases.read_field 3|apply eq_reflexivity|exact tt]|].
   eapply(recursive_premise _ var_rule R m H (Succ V)(invoke Tree[a;E;unary TVar j;q;d]) 0 Lookup [Var 1;Var 4;Var 3]);[cbn;lia|reflexivity|apply here].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 2;Var 4]);[split;[eapply ArithmeticPairDeductions.second;ObservationCases.read_field 2|split;[apply eq_reflexivity|exact tt]]|].
   eapply(external_premise _ var_rule R m H (Succ V)(invoke Tree[a;E;unary TVar j;q;d]) 0 Natural [Var 2;Var 4]);[cbn;lia|reflexivity|apply here].
Qed.

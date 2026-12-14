(** The terminal ground token and every demand below a lambda/application
    carry the formation invariant required by the inverse. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Import OriginalApp Domain Rows.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticRelativeHornConstruction ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticClauseFormula
 ArithmeticHornProofs ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticHornInstanceSyntax
 ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation row V H:=(fact H(Succ V)).
Theorem ground G V R m H (md:derives G(ObservationProgram.model V R m H))(pay:derives G(Le(invoke Scope[atom NZero])V)):
 derives G(row V H Scope[atom NZero]).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G ObservationProgram.program form_ground 10 V R m H (Succ V)(fun _=>Zero));
 [reflexivity|exact md|intros i I;cbn in I;lia|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|
 apply ArithmeticSuccessorDeductions.successor_monotone,pay].
Qed.
Theorem lambda G V R m H q xs t (md:derives G(ObservationProgram.model V R m H))
 (formed:derives G(row V H Scope[q]))(edge:derives G(Eq (pair_term xs t) q)):
 derives G(And(row V H Context[xs])(row V H Scope[t])).
Proof.
 assert(o:derives G(row V H Scope[pair_term xs t])).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [q]);[split;[apply symmetry;exact edge|exact tt]|exact formed]. }
 eapply(ObservationCases.cases_for _ _ Domain.forms);[exact md|exact o|].
 cbn[branches];repeat split;unfold branch.
 - apply false_elim;eapply(ArithmeticTreeDeductions.pair_small _ (up 0 xs) (up 0 t) 0 ltac:(lia));apply symmetry.
   eapply(argument _ form_ground _ _ _ _ Scope[atom NZero][pair_term xs t] 0);[reflexivity|apply here].
 - unfold ArithmeticQuantifierBlocks.raise;cbn[rename_formula];rewrite !fact_rename;cbn[map].
   match goal with |-derives (?P::?C) _=>pose(eq:=argument (P::C) form_arrow R m H (Succ V) Scope[pair_term(Var 0)(Var 1)][pair_term xs t] 0 eq_refl (here C P)) end.
   apply and_intro.
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0]);[split;[eapply ArithmeticPairDeductions.first;exact eq|exact tt]|].
     eapply(recursive_premise _ form_arrow R m H (Succ V)(invoke Scope[pair_term xs t]) 0 Context[Var 0]);[cbn;lia|reflexivity|apply here].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1]);[split;[eapply ArithmeticPairDeductions.second;exact eq|exact tt]|].
     eapply(recursive_premise _ form_arrow R m H (Succ V)(invoke Scope[pair_term xs t]) 1 Scope[Var 1]);[cbn;lia|reflexivity|apply here].
Qed.
Theorem application G V H T K R m q xs
 (md:derives G(ObservationProgram.model V R m H))(big:derives G(ObservationProgram.model T R m K))
 (space:room G T V)(formed:derives G(row V H Scope[q]))(domain:derives G(row V H Context[xs])):
 derives G(row T K Scope[pair_term xs q]).
Proof.
 pose(le:=transitive _ _ _ _ (increasing 500 G V) space).
 eapply OriginalApp.arrow;[exact big|exact(Rows.copy _ _ _ _ _ _ _ _ _ le md big formed)|exact(Rows.copy _ _ _ _ _ _ _ _ _ le md big domain)|].
 assert(f:fits G V[xs;q]) by (cbn[fits];repeat split;first[exact(within _ _ _ _ _ 0 domain)|exact(within _ _ _ _ _ 0 formed)|exact tt]).
 eapply transitive;[Rows.charge G V [xs;q] f (invoke Scope[pair_term(Var 0)(Var 1)])|exact space].
Qed.
Print Assumptions ground.
Print Assumptions lambda.
Print Assumptions application.

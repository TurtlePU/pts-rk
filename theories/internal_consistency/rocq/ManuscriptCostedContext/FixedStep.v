(** Choose both terminal table widths once. An actual measured witness
    produced in any auxiliary table then supplies the bounded step output. *)
From Stdlib Require Import List Lia.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
From ManuscriptCostedTerminal Require MeasuredStep MeasuredStages MeasuredEndpoint MarkerCost.
From ManuscriptArithmeticTerminal Require FreshTest SortObservation.
From ManuscriptArithmeticTransport Require ObservationReserve ObservationGrid StepWitnesses TraceActions.
From ManuscriptObserverWindow Require AcceptedWindow.
From ManuscriptObservationCost Require CostProgram.
From ObserverExpansion Require Rows.
From ManuscriptCostedContext Require Quadratic.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticGroundHornSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation price:=ArithmeticEnvelope.price.
Local Abbreviation scale:=ArithmeticEnvelope.scale.
Local Abbreviation ceiling:=MeasuredStages.ceiling.
Local Abbreviation selected:=FreshTest.selected.
Local Abbreviation world:=FreshTest.world.
Local Abbreviation probe:=SortObservation.probe.
Local Abbreviation params:=MeasuredEndpoint.params.
Definition limit M:=price(ceiling M).
Definition external m V:=Add m(Add selected(Add world V)).
Definition observer m V M:=Add(FreshTest.needed V)(AcceptedWindow.observation_width(external m V)(limit M)).
Definition costs M:=Add MarkerCost.fee(AcceptedWindow.cost_width(limit M)).
Lemma price_fits G M k h (B:derives G(Le(scale k)(ceiling M)))(P:derives G(Le h(price k))):
 derives G(Le h(limit M)).
Proof. eapply transitive;[exact P|apply Quadratic.monotone;eapply transitive;[apply Quadratic.unscale|exact B]]. Qed.
Lemma pack G a t d p h k (P:derives G(MeasuredStages.pair_rows a t d p h))(B:derives G(Le h(price k))):
 derives G(MeasuredStep.output a t p k).
Proof.
 unfold MeasuredStep.output;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>nth i [h;d] Zero)).
 - pose proof(and_right _ _ _ P) as weight;intros [|[|i]] lt;try lia;apply ArithmeticDiscreteOrder.reflects;
   [exact(field_bound _ _ _ _ _ 3 weight)|exact(field_bound _ _ _ _ _ 1 weight)].
 - cbn[subst_formula];rewrite MeasuredStages.rows_sub;unfold MeasuredStages.pair_rows,ObservationGrid.map_terms;
   apply and_intro.
   + rewrite !ArithmeticLocalAssignments.assign_up;exact P.
   + lazymatch goal with |-derives _ (Le _ (subst_term ?s _))=>change (derives G(Le h(price(subst_term s(ArithmeticClauseFormula.up 2 k))))) end.
     rewrite ArithmeticLocalAssignments.assign_up;exact B.
Qed.
Lemma fields G m V t (T:derives G(Le t V)):Rows.fits G(external m V)[m;selected;world;t].
Proof.
 unfold external;cbn[Rows.fits];repeat split;first[exact tt|apply ArithmeticAdditionCancellation.extend_right|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]|
 eapply transitive;[exact T|eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]]].
Qed.
Theorem receive G R m V M O K X S U J t d p h k
 (src:derives G(ObservationProgram.model X R m S))(src_cost:derives G(CostProgram.model U J))
 (target:derives G(ObservationProgram.model(observer m V M) R m O))(target_cost:derives G(CostProgram.model(costs M)K))
 (T:derives G(Le t V))(B:derives G(Le(scale k)(ceiling M)))(rate:derives G(Le h(price k)))
 (result:derives G(CostProgram.accepted X S U J true selected world t probe d p h)):
 derives G(MeasuredStep.output(params(observer m V M)O(costs M)K)t p k).
Proof.
 apply pack with(d:=d)(h:=h);[|exact rate].
 eapply(AcceptedWindow.copy _ _ _ _ _ _ _ _ _ _ _ (external m V)(limit M));
 [exact src|exact src_cost|exact target|exact target_cost|apply fields,T|exact(price_fits _ _ _ _ B rate)|
 apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left|exact result].
Qed.
Print Assumptions receive.

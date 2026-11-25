(** Compare an arbitrary-grade accepting worker with an original checker
    substitution/readback, even when they were computed in different tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram
 ArithmeticFusedHigherReadbackRows ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceSingletonReadback ArithmeticFusedOuterComparison ArithmeticFusedZeroModelChoice
 ArithmeticFusedZeroSelection ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticVariableListBounds ArithmeticTypedSourceLeafPackets ArithmeticNeutralClassifierReadback
 ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticTypedDestinationCarriers ArithmeticSuccessorDeductions.
Module ArithmeticFusedHigherReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation work P op xs:=(ArithmeticHereditaryFacts.fact (worker_table P)(Succ(worker_bound P)) op xs).
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)n U t u x h).
Local Abbreviation extent:=ArithmeticFusedOuterComparison.extent. Local Abbreviation lim:=ArithmeticVariableListBounds.limit.
Local Abbreviation sh:=ArithmeticTypedSourceSubstituteReadback.scope_heads. Local Abbreviation wh:=ArithmeticTypedSourceSingletonReadback.heads.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition cost P N n U t:=let d:=extent n U t in sum [syntax_bound P;syntax_bound N;normal_bound N;worker_bound N;ArithmeticPolynomialWorkerScope.capacity d;
 ArithmeticFusedDomainQuotation.capacity d;lim n;sum (sh n U U t);sum (wh n (lim n) U U)].
Lemma cost_ren P N n U t f:rn f (cost P N n U t)=cost (rename_parameters f P)(rename_parameters f N)(rn f n)(rn f U)(rn f t).
Proof. unfold cost;rewrite ArithmeticFusedOuterComparison.sum_ren;cbn [map];rewrite ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename,
 !ArithmeticVariableListBounds.limit_rename,!ArithmeticFusedOuterComparison.sum_ren,ArithmeticTypedSourceSubstituteReadback.scope_heads_rename,
 ArithmeticTypedSourceSubstituteReadback.heads_rename,ArithmeticVariableListBounds.limit_rename;unfold extent,sum;cbn [fold_right rename_term];reflexivity. Qed.
Definition input P N rank n U t out seen x h:=And (conditions P)(And (conditions N)(And (nf N n U)(And (nf N (Succ n)t)
 (And (work N ArithmeticHereditaryProgram.SubstituteForm [rank;Zero;n;t;U;out])(rhs P n U t seen x h))))).
Lemma input_ren P N rank n U t out seen x h f:rename_formula f (input P N rank n U t out seen x h)=input (rename_parameters f P)(rename_parameters f N)(rn f rank)(rn f n)
 (rn f U)(rn f t)(rn f out)(rn f seen)(rn f x)(rn f h).
Proof. unfold input;cbn [rename_formula];rewrite !conditions_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticHereditaryFacts.fact_rename,ArithmeticNeutralClassifierReadback.pair_ren;reflexivity. Qed.
Section Common.
Variables (G:list formula) (P N:parameters) (rank n U t out seen x h R F W E:term).
Let w:=cost P N n U t. Let L:=ArithmeticTypedModelSyntax.instance w R F W E. Let d:=extent n U t.
Context (r:derives G (input P N rank n U t out seen x h))(m:derives G (ArithmeticTypedModelSyntax.point w R F W E)).
Let ml:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ m.
Local Ltac pick_cost:=unfold w,cost;ArithmeticFusedZeroSelection.pick.
Local Ltac syntax:=eapply transitive with (t:=w);[pick_cost|apply ArithmeticTypedModelSyntax.syntax_cover].
Local Ltac normal:=eapply transitive with (t:=w);[pick_cost|apply ArithmeticTypedModelSyntax.normal_cover].
Local Ltac worker:=match goal with |-derives G (Le ?x _)=>change (derives G (Le x w));pick_cost end.
Definition compare:derives G (Eq seen out).
Proof.
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes N L)) by (apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field r|apply and_intro;
 [apply ArithmeticTypedSourceTransfer.joint;exact ml|apply and_intro;[syntax|normal]]]).
 eapply (ArithmeticFusedHigherReadbackRows.compare G P L rank n U t out seen x h).
 - unfold ArithmeticFusedHigherReadbackRows.packet;apply and_intro;[exact ml|apply and_intro;[field r|apply and_intro;[syntax|apply and_intro;[syntax|apply and_intro;[worker|apply and_intro]]]]].
   + unfold sh;cbn [ArithmeticTypedSourceLeafPackets.fits];repeat apply and_intro;try apply eq_reflexivity.
     all:eapply transitive with (t:=sum (sh n U U t));[unfold sh;ArithmeticFusedZeroSelection.pick|syntax].
   + apply and_intro;[|apply and_intro;[|field r]].
     * unfold wh;cbn [ArithmeticTypedSourceLeafPackets.fits];repeat apply and_intro;try apply eq_reflexivity.
       all:eapply transitive with (t:=sum (wh n (lim n) U U));[unfold wh;ArithmeticFusedZeroSelection.pick|worker].
     * eapply (ArithmeticTypedDestinationCarriers.worker G N L ArithmeticHereditaryProgram.SubstituteForm);[field r|exact ml|syntax|worker|field r].
 - eapply (ArithmeticFusedDomainQuotation.quote G L d);[exact ml|syntax|normal| | |].
   + eapply transitive;[apply successor_right,reflexive|];unfold d,extent;ArithmeticFusedZeroSelection.pick.
   + unfold d,extent;ArithmeticFusedZeroSelection.pick.
   + eapply (ArithmeticTypedSourceTransfer.auxiliary G N L ArithmeticNormalizedProgram.Normal);[exact inc|field r].
 - eapply (ArithmeticFusedDomainQuotation.quote G L d);[exact ml|syntax|normal| | |].
   + unfold d,extent;ArithmeticFusedZeroSelection.pick.
   + unfold d,extent;ArithmeticFusedZeroSelection.pick.
   + eapply (ArithmeticTypedSourceTransfer.auxiliary G N L ArithmeticNormalizedProgram.Normal);[exact inc|field r].
Defined.
End Common.
Definition identify G P N rank n U t out seen x h (r:derives G (input P N rank n U t out seen x h)):derives G (Eq seen out).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (cost P N n U t));intros J f move R F W E m paid;rewrite cost_ren in m.
 pose proof (move _ r) as r0;rewrite input_ren in r0. exact (compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 m).
Defined.
End ArithmeticFusedHigherReadback.
Print Assumptions ArithmeticFusedHigherReadback.identify.

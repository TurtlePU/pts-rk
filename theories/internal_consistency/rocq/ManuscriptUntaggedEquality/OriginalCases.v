(** The physical original-rule induction. Every recursively used equality
    is obtained from the literal children list and its paid earlier digit. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require SourceAmbient SourceRule PaidOccurrence PhysicalPremise OccurrenceRows
 ReflexiveStep MiddleStep ProductStep StructuralSteps PriorOccurrence StagePrices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerRules
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation bill := (ArithmeticTermTowerBounds.iterate StagePrices.storage).
Definition beta := forall G e c z n A b u y,
 PaidOccurrence.input G e c z ->
 derives G(fact(e 1)(Succ(e 0)) Scope[n;u]) -> derives G(fact(e 1)(Succ(e 0)) Scope[Succ n;b]) ->
 derives G(fact(e 1)(Succ(e 0)) Substitute[Zero;u;b;y]) ->
 derives G(OccurrenceRows.packet e (bill z) n (binary TApp (binary TLam A b) u) y).

Local Ltac extract H := first [exact H|exact(and_left _ _ _ H)|let next:=constr:(and_right _ _ _ H) in extract next].
Local Ltac unsigned :=
 intros G e c cs ctx raw root src rows tests guards forest0;rewrite Occurrence.at_occurrence;apply OccurrenceRows.nonsigned;discriminate.
Local Ltac start clause :=
 intros G e c cs ctx raw root src rows tests guards forest0;
 unfold assumptions in ctx; rewrite SourceAmbient.apply_data in ctx;
 cbn [clause ArithmeticHornProofs.premises make ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in guards;
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guards;
 cbn [judgment rule_code subgoals] in root,forest0 |- *;
 rewrite Occurrence.at_occurrence;
 assert (depth:derives G(fact(e 1)(Succ(e 0))Natural[Var 0;Var 2])) by extract guards;
 pose (list_bound:=children_below _ _ _ _ _ root);
 eapply (SourceRule.stage _ e _ _ _ _ _ _ (Var 2));[exact ctx|exact depth|exact (PaidOccurrence.positive _ _ _ _ _ root)|];
 intros J f v move slot;
 pose (context:=PaidOccurrence.ambient _ _ _ _ slot);
 pose (ready:=and_left _ _ _ (and_right _ _ _ context));
 pose (models:=and_left _ _ _ ready);
 pose (raw_room:=PaidOccurrence.raw_width _ _ _ _ slot);
 pose (six_room:=PaidOccurrence.six_width _ _ _ _ slot);
 cbn [forest] in forest0;
 try rewrite !ArithmeticBinaryConstructors.binary_rename.
Local Ltac premise move slot list_bound guards dep row :=
 lazymatch type of row with
 | derives _ (child _ _ _ (ej ?d ?D ?x ?y ?A)) =>
    exact (SourceRule.selected _ _ _ _ _ d D x y A dep _ _ move slot list_bound ltac:(extract guards) row)
 end.
Local Ltac first_child forest0 move slot list_bound guards dep := let row:=constr:(and_left _ _ _ forest0) in premise move slot list_bound guards dep row.
Local Ltac second_child forest0 move slot list_bound guards dep := let row:=constr:(and_left _ _ _ (and_right _ _ _ forest0)) in premise move slot list_bound guards dep row.
Local Ltac guard_at G move guards t :=
 let g:=fresh in assert(g:derives G t) by extract guards;
 let r:=fresh in pose proof(move _ g)as r;rewrite fact_rename in r;exact r.

Theorem cases (contract : beta) : rule_cases schema SourceAmbient.assumptions.
Proof.
 unfold rule_cases;cbn [ArithmeticCheckerRules.rules cases_for all_layouts fst snd]. repeat split;try exact tt.
 1-8:unsigned.
 - start rule_reflexivity.
   exact (ReflexiveStep.reflexive J (sites(act f e)) v _ _ models raw_room (PaidOccurrence.raw_code _ _ _ _ slot) six_room).
 - start rule_symmetry. eapply StructuralSteps.reverse;[exact six_room|first_child forest0 move slot list_bound guards (Var 2)].
 - start rule_transitivity.
   pose (space:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ context))).
   eapply (MiddleStep.transitivity J _ _ _ _ _ _ _ v _ _ (rn f (Var 5)) _).
   + exact (and_left _ _ _ (and_left _ _ _ context)).
   + exact models.
   + exact (and_left _ _ _ space).
   + exact (and_left _ _ _ (and_right _ _ _ space)).
   + exact six_room.
   + guard_at G move guards (fact(e 1)(Succ(e 0))Scope[Var 2;Var 5]).
   + first_child forest0 move slot list_bound guards (Var 2).
   + second_child forest0 move slot list_bound guards (Var 2).
 - start rule_beta. eapply contract;[exact slot| | |].
   + guard_at G move guards (fact(e 1)(Succ(e 0))Scope[Var 2;Var 7]).
   + guard_at G move guards (fact(e 1)(Succ(e 0))Scope[Succ(Var 2);Var 6]).
   + guard_at G move guards (fact(e 1)(Succ(e 0))Substitute[Zero;Var 7;Var 6;Var 13]).
 - start rule_product_equality. eapply ProductStep.product;[exact ready|exact raw_room|first_child forest0 move slot list_bound guards (Var 2)|second_child forest0 move slot list_bound guards (Succ(Var 2))].
 - start rule_lambda_equality. eapply StructuralSteps.abstraction;[exact models|exact raw_room|second_child forest0 move slot list_bound guards (Succ(Var 2))].
 - start rule_application_equality. eapply StructuralSteps.application;[exact models|exact raw_room|first_child forest0 move slot list_bound guards (Var 2)|second_child forest0 move slot list_bound guards (Var 2)].
 - start rule_equality_conversion. eapply PriorOccurrence.widen;[first_child forest0 move slot list_bound guards (Var 2)|apply ArithmeticTermTowerBounds.increasing].
Qed.
Print Assumptions cases.

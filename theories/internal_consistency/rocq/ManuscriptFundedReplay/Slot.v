(** Recover the entry context from the actual application and the successor
    and grade from product generation at the measured operator child. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require Application ProductRows RuleGraph CutCodomain.
From ManuscriptFundedEntrance Require Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticNaturalFunctionality
 ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticCallArguments ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition old G W R a (guard:derives G(RuleGraph.guard W R RuleGraph.application a)):
 derives G(And(row W R Natural[a 0;a 2])(And(row W R Context[a 2;a 1])
  (And(row W R Scope[a 2;a 7])(row W R Substitute[Zero;a 7;a 5;a 8])))).
Proof.
 unfold RuleGraph.guard in guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_application make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guard;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard.
 repeat first[part guard|apply and_intro].
Qed.
Definition entry G W R V H Q S b cap q (a w:env) U K p
 (e:=CutCodomain.window W R V H Q S b cap q(a 0)(a 1)(a 4)(w 0)(a 7)(a 5)(w 3)U K)
 (raw:derives G(model W R(Succ W)))(guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (forms:derives G(ProductRows.data(Application.env_for W R V H(a 0)(a 1)(a 4)(a 5)p)w)):
 derives G(Original.data e(w 1)(w 5)).
Proof.
 pose(facts:=old _ _ _ _ guard).
 unfold ProductRows.data in forms;cbn[ArithmeticClauseInvariant.formulas]in forms.
 pose(num:=and_left _ _ _ forms).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique G W R(a 0)(a 2)(w 1)raw(and_left _ _ _ facts)num).
 unfold Original.data;apply and_intro;[exact num|].
 apply and_intro;[eapply two_equal;[exact eq|apply eq_reflexivity|exact(and_left _ _ _(and_right _ _ _ facts))]|].
 apply and_intro;[eapply two_equal;[exact eq|apply eq_reflexivity|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ facts)))]|].
 apply and_intro;part forms.
Qed.
Print Assumptions entry.

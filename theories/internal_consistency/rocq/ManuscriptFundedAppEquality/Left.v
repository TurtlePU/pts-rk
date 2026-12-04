(** The left application determines the classifier in original rule 14. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedApplication Require Site Select Packed.
From ManuscriptFundedStructural Require Stage Visible Ports.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedSource Require Bill.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppPorts CutAppChildren CutPlan RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticTypedSourceApplicationRules
 ArithmeticSourceJudgmentFields ArithmeticCallSyntax ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rn:=rename_term.
Definition application (a:env):=CutAppChildren.app_regs(a 0)(a 1)(a 2)(a 4)(a 5)(a 6)(a 8)(a 10).
Definition regs(w a:env):=CutAppPorts.terms w(ap(a 6)(a 8))(a 10)(w 16)(w 17).
Definition label(w:env):=tj(w 2)(w 3)(w 16)(w 17).
Ltac guard_fields h:=unfold RuleGraph.guard in h;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application_equality
 ArithmeticCheckerRules.rule_application make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h;cbn [map subst_term]in h.
Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma projected G W R a (guard:derives G(RuleGraph.guard W R node a)):
 derives G(RuleGraph.guard W R RuleGraph.application(application a)).
Proof. guard_fields guard;unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_application make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term application CutAppChildren.app_regs nth];
 repeat first[part guard|apply and_intro].
Qed.
Section At.
Context {G mode e v s a ps n g tape w m}(D:Stage.data G node mode e v s a ps n g tape w m).
Definition visible:=Visible.signed G mode e w(a 0)(a 1)(ap(a 6)(a 8))(ap(a 7)(a 9))(a 10)(v 3)(Stage.syntax D).
Definition at_depth:derives G(fact(e 2)(Succ(e 1))Natural[w 0;a 2]).
Proof.
 pose(gd:=Stage.guard D);guard_fields gd.
 eapply two_equal;[exact(and_left _ _ _ visible)|apply eq_reflexivity|part gd].
Qed.
Lemma choose:derives G(Packed.result mode e(regs w a)(application a)(label w)).
Proof.
 apply(Select.at_layout G mode e(regs w a)(application a)tape(label w)(v 6)n g).
 constructor;[exact(Stage.setup D)|exact(Stage.geometry D)|exact(Stage.roots D)|
 exact(Bill.paid _ _ (Stage.geometry D)(Stage.fees D))| |exact(projected _ _ _ _ (Stage.guard D))|].
 - apply and_intro;[apply and_intro|exact(Frame.validate _ _ _ _ _ (Stage.num D)(Stage.context_row D))].
   + destruct mode;exact(Stage.history D).
   + apply or_right,or_left.
     apply and_intro;[apply ArithmeticTypedSourceApplicationRules.tj_equal;first[exact(and_left _ _ _ visible)|
      exact(and_left _ _ _(and_right _ _ _ visible))|apply eq_reflexivity]|].
     pose(actions:=and_right _ _ _(and_right _ _ _(and_right _ _ _ visible))).
     exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _(and_left _ _ _ actions)(and_right _ _ _(and_right _ _ _ actions)))).
 - pose(first:=fst(Stage.children D 0 ltac:(cbn;lia))).
   exact(snd(ManuscriptFundedStructural.Ports.ej_fits G (a 0)(a 1)(a 6)(a 7)(pi(a 4)(a 5))(e 1)
    (Workspace.field _ _ _ _ _ 1 first))).
Qed.
End At.
Print Assumptions choose.

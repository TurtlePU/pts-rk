(** Expose the original operand and the measured family selected by the
    operator's regularity induction hypothesis. The cut price is paid by
    the application code, even when the chosen family proof exceeds it. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredRow Children ProductRows ProductGeneration.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticSourceModelWitnesses ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
From ManuscriptFullCutOperator Require Witness Generation.
From ManuscriptFormationGraph Require Application CutCodomain RuleGraph.
From ManuscriptFundedEntrance Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticCheckerRules ArithmeticNaturalFunctionality.
Local Abbreviation env_for:=ManuscriptFormationGraph.Application.env_for.
From ManuscriptFormationOperator Require Application.
From ManuscriptFormationGraph Require CutClause AppView.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticPairDeductions ArithmeticEquality.
Local Abbreviation node:=ManuscriptFormationOperator.Application.code.
Definition decoded (a:env) n i:=match i with 2=>n|_=>a i end.
Local Ltac open_guards :=unfold RuleGraph.guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.

Local Ltac pairs E l:=let x:=fresh "field" in let t:=fresh "tail" in
 pose proof(ArithmeticPairDeductions.first _ _ _ _ _ E)as x;pose proof(ArithmeticPairDeductions.second _ _ _ _ _ E)as t;clear E;rename t into E;rename x into l.
Lemma guards G W R b a
 (given:derives G(RuleGraph.guard W R RuleGraph.application b))
 (same:derives G(Eq(RuleGraph.key RuleGraph.application b)(RuleGraph.key RuleGraph.application a)))
 (label:derives G(Eq(RuleGraph.label RuleGraph.application b)(RuleGraph.label RuleGraph.application a))):
 derives G(RuleGraph.guard W R RuleGraph.application(decoded a(b 2))).
Proof.
 pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ same).
 pairs tail d. pairs tail C. pairs tail A. pairs tail B. pairs tail fn. pairs tail arg.
 pose(out:=snd(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ label)))).
 unfold RuleGraph.guard in given;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in given;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in given.
 open_guards.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ d(eq_reflexivity _ _)(and_left _ _ _ given))|]. apply and_right in given.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)C(and_left _ _ _ given))|]. apply and_right in given.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)A(and_left _ _ _ given))|]. apply and_right in given.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)B(and_left _ _ _ given))|]. apply and_right in given.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)fn(and_left _ _ _ given))|]. apply and_right in given.
 apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)arg(and_left _ _ _ given))|]. apply and_right in given.
 exact(and_intro _ _ _ (ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)arg B out(and_left _ _ _ given))(eq_reflexivity _ _)).
Qed.

Theorem inspect G W R a p q Z (raw:derives G(model W R(Succ W)))
 (src:derives G(rr W R Tree[node a p q;RuleGraph.label RuleGraph.application a]))
 (use:forall J f n,mv G J f ->derives J(RuleGraph.guard(rn f W)(rn f R)RuleGraph.application(decoded(act f a)n))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(CutClause.tree _ _ _ _ _ _ raw src).
 intros k J f b cs m lab root ls gd tests.
 rewrite ManuscriptFormationOperator.Application.code_ren in root;rewrite CutClause.label_ren in lab.
 pose(keys:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ root)).
 destruct k.
 all:try solve[let op:=match type of gd with derives _ (RuleGraph.guard _ _ ?op _)=>op end in
 let n:=eval cbv [RuleGraph.rank] in (RuleGraph.rank op) in
 apply false_elim;exact(AppView.literal_disjoint J (encode_nat n)(encode_nat 6)ltac:(discriminate)
  (ArithmeticPairDeductions.first _ _ _ _ _ keys))].
 exact(use J f(b 2)m(guards _ _ _ _ _ gd keys lab)).
Qed.

Theorem children G W R a p q (raw:derives G(model W R(Succ W)))
 (src:derives G(rr W R Tree[node a p q;RuleGraph.label RuleGraph.application a])):
 derives G(And(rr W R Tree[p;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))])(rr W R Tree[q;tj(a 0)(a 1)(a 7)(a 4)])).
Proof.
 pose(data:=AppView.from_tree G W R(a 0)(a 1)(a 4)(a 5)(a 6)(a 7)(a 8)(codes[p;q])raw src).
 eapply(ManuscriptFormationGraph.Application.site G W R _ _ _ (node a p q) _ _ _ _ _ _ _ raw(eq_reflexivity _ _)(and_left _ _ _ data)).
 intros J f pc qc m shape op arg.
 rewrite ManuscriptFormationOperator.Application.code_ren in shape.
 pose(slot:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ shape)).
 pose(P:=ArithmeticPairDeductions.first _ _ _ _ _ slot).
 pose(Q:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ slot)).
 cbn[rename_formula];rewrite !fact_rename;cbn[map];rewrite !ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename.
 exact(and_intro _ _ _ (two_equal _ _ _ _ _ _ _ _ P(eq_reflexivity _ _)op)(two_equal _ _ _ _ _ _ _ _ Q(eq_reflexivity _ _)arg)).
Qed.
Print Assumptions inspect.
Print Assumptions children.

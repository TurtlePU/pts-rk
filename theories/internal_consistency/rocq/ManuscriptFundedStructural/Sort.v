(** Original axiom U_i : U_0 with its literal context child. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticNumericFiniteModel.
From ManuscriptFundedStructural Require Stage Envelope Ports Visible.
From ManuscriptFormationGraph Require CutFrames CutPlan CutBranches CutAppChildren CutAppBase RuleGraph.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Rules.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.sort.
Local Abbreviation U:= (unary TSort).
Definition fresh(w a:env)m:env:=fun i=>nth i[w 2;w 3;m;Zero;a 4;a 5]Zero.
Local Ltac guards:=unfold RuleGraph.guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_sort make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term].
Lemma local:Stage.local node.
Proof.
 intros G mode e v s a ps n g tape w m Z h D pred use.
 pose(vis:=Visible.typed _ _ _ _ (a 0)(a 1)(U(a 4))(U(nc 0))(v 3)(Stage.syntax D)).
 pose(sd:=and_left _ _ _ vis);pose(sc:=and_left _ _ _(and_right _ _ _ vis));pose(values:=and_right _ _ _(and_right _ _ _ vis)).
 pose(tm:=Stage.fixed_sort D _ _ (and_left _ _ _(and_right _ _ _ values))).
 pose(ty:=Stage.fixed_sort D _ _ (and_right _ _ _(and_right _ _ _ values))).
 assert(source:derives G(And(fact(e 2)(Succ(e 1))Natural[a 0;a 2])(And(fact(e 2)(Succ(e 1))Context[a 2;a 1])
  (And(fact(e 2)(Succ(e 1))Natural[a 4;a 5])(Eq Zero Zero))))).
 { pose proof(Stage.guard D) as gd;revert gd;unfold RuleGraph.guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_sort make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];auto. }
 pose(rank:=and_left _ _ _(and_right _ _ _(and_right _ _ _ source))).
 pose(depth:=two_equal _ _ _ _ _ _ _ _ sd(eq_reflexivity _ _)(and_left _ _ _ source)).
 pose(reg:=fresh w a m).
 assert(fit:Workspace.small G reg(e 7)).
 { intros [|[|[|[|[|[|i]]]]]];unfold reg,fresh;cbn[nth];try solve[destruct i;apply zero].
   all:first[exact(Stage.tip_bound D 2 ltac:(lia))|exact(Stage.tip_bound D 3 ltac:(lia))|apply zero|
   eapply transitive;[exact(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ (Stage.dest D)
    (and_left _ _ _(Stage.num D))(and_right _ _ _(Stage.num D)))|exact(Stage.tip_bound D 2 ltac:(lia))]|
   eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 0 rank)|exact(Workspace.field _ _ _ _ _ 1 rank)]|exact(Stage.wb D)]]. }
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ use).
 refine(CutPlan.Replay G Frame.rel mode e v s node a ps reg h pred _ fit _ (eq_reflexivity _ _) _).
 - eapply ArithmeticEquality.transitivity;[|apply ArithmeticEquality.symmetry;exact(and_left _ _ _ values)].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;first[apply eq_reflexivity|apply ArithmeticEquality.symmetry;first[exact tm|exact ty]].
 - guards;exact(and_intro _ _ _ (Stage.num D)(and_intro _ _ _ (Stage.context_row D)(and_intro _ _ _ (Stage.copy D _ _ rank)(eq_reflexivity _ _)))).
 - intros i j idx;pose(out:=CutAppChildren.goal_budget G e node reg fit(Stage.price D)i j idx).
   destruct i as [|[|i]];try discriminate;inversion idx;subst j.
   exact(Ports.context (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)(Stage.history D)(fun i hi=>Stage.fields D i ltac:(lia))
    (Stage.tape_paid D _ depth)(Stage.num D)(Stage.context_row D)sd sc(fst(Stage.children D 0 ltac:(cbn;lia)))out).
Qed.
Theorem rule:Rules.at_rule node.
Proof. apply Envelope.rule,Stage.positive;[intro;cbn;lia|exact local]. Qed.
Print Assumptions rule.

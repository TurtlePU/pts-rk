(** Write both physical products and form the literal maximum universe. The
    transported child is the right family under the new declaration. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredProductRule Require Intake.
From ManuscriptMeasuredBinder Require Graft Projection Products.
From ManuscriptSourceTypingCases Require Import Universes.
From ManuscriptMeasuredRules Require Classifier Generic Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side Reserve.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require PacketSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTypedSourceContextOrigin
 ArithmeticHornInstanceSyntax ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap:=Intake.parent.

Section Rule.
Context {G W R lo out a p q}
 (raw:derives G(model W R(Succ W)))
 (node:derives G(tree W R(cap a p q)(RuleGraph.label op a)))
 (gd:derives G(RuleGraph.guard W R op a))
 (fund:derives G(Intake.bill W R lo out a p q)).
Local Definition extracted:=Intake.take _ _ _ _ _ _ _ _ node fund.
Local Definition bill:=Intake.short _ _ _ _ _ _ _ _ extracted.
Local Definition small_key:le G(cap a p q)lo:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 node)(and_left _ _ _ fund).
Theorem left: derives G(Side.saved out(RuleGraph.label RuleGraph.product(Projection.product false a))(cap a p q)).
Proof. exact(Products.side _ _ _ _ _ false _ _ _ raw node gd bill). Qed.

Theorem classifier:derives G(Side.saved out(tj(a 0)(a 1)(U(a 13))(U(nc 0)))(cap a p q)).
Proof.
 pose(orig:=ArithmeticTypedSourceContextOrigin.present G W R p ArithmeticTypedSourceContextOrigin.equal_case
    (a 0)(a 1)(pair_term(a 4)(pair_term(a 5)(U(a 8)))) raw(Intake.domain_tree _ _ _ _ _ _ _ _ extracted)).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ orig);intros J f y move before ctx.
 rewrite Side.moved,ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename.
 pose proof(move _ gd)as g;rewrite Generic.guards in g.
 open_guard ArithmeticCheckerRules.rule_product_equality g.
 pose proof(move _ raw)as src;rewrite model_rename in src.
 pose proof(move _ (and_left _ _ _(and_right _ _ _ bill)))as price;
 cbn [rename_formula]in price;rewrite ArithmeticTermTowerBounds.iterate_rename in price.
 pose(limit:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _
       (RuleStorage.component [p;q] 0 G))(Projection.last G (RuleGraph.label op a)(RuleGraph.key op a)[p;q])).
 apply(Universes.save J(rn f W)(rn f R)(rn f lo)(rn f out)
  (rn f(a 0))(rn f(a 1))(rn f(a 2))(rn f(a 13))(rn f(a 12))y _ src(move _ (and_left _ _ _ bill))price).
 - pull g.
 - pull g.
 - left;pull g.
 - exact ctx.
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact before|exact(move _ limit)].
 - exact(move _ small_key).
Qed.

Theorem from_family z h (grow:le G lo z)(pay:le G(it 2442 z)out)
 (dom:le G p h)(within:le G(Succ h)(cap a p q))
 (family:derives G(Side.saved z(Intake.new_body a)h)):
 derives G(PacketSchedule.packet Classifier.joint out(cap a p q)(RuleGraph.label op a)).
Proof.
 pose(data:=extracted);pose(src:=and_left _ _ _ bill);pose(wz:=transitive _ _ _ _ src grow).
 pose(fn:=and_right _ _ _(Intake.domains _ _ _ _ _ _ _ _ data)).
 pose(v:=Projection.product true a).
 assert(right:derives G(Side.saved out(RuleGraph.label RuleGraph.product v)(cap a p q))).
 { apply(Graft.save G W R z out RuleGraph.product v h (cap a p q) raw wz pay
    (fun i=>transitive _ _ _ _ (Projection.fit _ _ _ true a gd i)wz)
    (Projection.guards _ _ _ true a gd)(eq_reflexivity _ _)).
   - split;[left;exact(Side.grow _ _ _ _ _ _ grow dom fn)|split;[left;exact family|exact tt]].
   - exact within.
   - exact(transitive _ _ _ _ small_key grow). }
 apply(ManuscriptMeasuredRules.Classifier.put _ _ _ _ _ _ _ _ (Joint.equality _ _ _ _ _ _ _ _ left right)).
 exact(Side.classify _ _ _ _ _ _ _ _ _ (reflexive _ _)(reflexive _ _)classifier).
Qed.
End Rule.
Print Assumptions left.
Print Assumptions classifier.
Print Assumptions from_family.

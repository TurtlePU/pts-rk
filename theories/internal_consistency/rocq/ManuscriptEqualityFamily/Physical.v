(** Price and replay for the two literal child digits of original rule 14. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Guards Walk Seed.
From ManuscriptFormationGraph Require Application ProductRows RuleGraph CutCollect CutState.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax
 ArithmeticNaturalFunctionality ArithmeticFactTransport ArithmeticCallBounds ArithmeticTermTowerBounds
 ArithmeticAdditionOrder ArithmeticEquality ArithmeticTowerFixedIteration ArithmeticPairDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Definition envelope p q:=codes[p;q].
Definition height p q:=Walk.height 7(envelope p q).
Lemma margin G a p q:le G(Walk.height 32(envelope p q))(Seed.parent a p q).
Proof.
 set(s:=envelope p q);set(r:=RuleGraph.key RuleGraph.application_eq a).
 change(le G(Walk.height 32 s)(pair_term(RuleGraph.label RuleGraph.application_eq a)(pair_term r s))).
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 change(le G(Walk.height 32 s)(Add(Add(numeral 32)(Mul(Add r s)(Add r s)))r)).
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply left_equality;[apply ArithmeticEquality.symmetry;exact(ArithmeticTowerFixedIteration.advance_add 32 G s)|].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.right_monotone.
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticPairDeductions.square_lower].
Qed.
Definition paid G a p q:le G(Succ(height p q))(Seed.parent a p q):=
 transitive _ _ _ _ (Walk.levels G 8 32 (envelope p q) ltac:(lia))(margin G a p q).
Definition min_height G p q:le G(Succ(envelope p q))(height p q):=Walk.levels G 1 7 _ ltac:(lia).
Definition wires (a w:env) Y i:=nth i[a 0;a 1;a 2;w 0;a 4;a 5;a 8;a 9;a 10;Y;w 2;w 4;w 3;w 5]Zero.
Definition params W R V H (a:env) p:=Application.env_for W R V H(a 0)(a 1)(a 4)(a 5)p.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)| let r:=constr:(and_right _ _ _ h)in pull r].
Local Ltac open_rule gd:=unfold RuleGraph.guard in gd;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application_equality make
 ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in gd;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in gd;cbn [map subst_term]in gd.
Section Node.
Context {G W R V H a w p Y} (raw:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))
 (gd:derives G(RuleGraph.guard W R RuleGraph.application_eq a))
 (forms:derives G(ProductRows.data(params W R V H a p)w))
 (cut:derives G(row W R Substitute[Zero;a 9;a 5;Y])).
Lemma inputs:Guards.source G W R(wires a w Y).
Proof.
 open_rule gd.
 unfold ProductRows.data in forms;cbn [ArithmeticClauseInvariant.formulas]in forms.
 assert(d:derives G(row W R Natural[a 0;a 2]))by(pull gd).
 assert(s:derives G(row W R Natural[a 0;w 1]))by(pull forms).
 assert(next:derives G(row W R Natural[w 0;Succ(w 1)]))by(pull forms).
 pose(same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw s d).
 constructor;cbn [wires nth];first[assumption|pull gd|pull forms|
 eapply two_equal;[apply eq_reflexivity|apply ArithmeticEquality.successor;exact same|exact next]].
Qed.
Lemma bounded:Workspace.small G(wires a w Y) W.
Proof.
 destruct inputs as [nd ctx next scA scB su sv al gr old fresh].
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]].
 all:first[exact(Workspace.field _ _ _ _ _ 0 nd)|exact(Workspace.field _ _ _ _ _ 1 nd)|
 exact(Workspace.field _ _ _ _ _ 1 ctx)|exact(Workspace.field _ _ _ _ _ 0 next)|
 exact(Workspace.field _ _ _ _ _ 1 scA)|exact(Workspace.field _ _ _ _ _ 1 scB)|
 exact(Workspace.field _ _ _ _ _ 1 su)|exact(Workspace.field _ _ _ _ _ 1 sv)|
 exact(Workspace.field _ _ _ _ _ 3 old)|exact(Workspace.field _ _ _ _ _ 3 fresh)|
 exact(Workspace.field _ _ _ _ _ 0 al)|exact(Workspace.field _ _ _ _ _ 1 al)|
 exact(Workspace.field _ _ _ _ _ 0 gr)|exact(Workspace.field _ _ _ _ _ 1 gr)|destruct i;apply zero].
Qed.
Theorem at_rows e q (bank:derives G(CutCollect.available e))(space:le G(Workspace.price W)(e 7))
 (depth_room:le G V(e 3))(cap:le G(Seed.parent a p q)(e 8))
 (eqn:derives G(row W R Tree[q;ej(a 0)(a 1)(a 8)(a 9)(a 4)]))
 (left:derives G(CutState.answer e(tj(a 0)(a 1)(a 8)(a 4))(envelope p q)))
 (right:derives G(CutState.answer e(tj(a 0)(a 1)(a 9)(a 4))(envelope p q))):
 derives G(CutState.answer e(ej(a 0)(a 1)Y(a 10)(U(w 3)))(height p q)).
Proof.
 pose(fee:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(paid G a p q))cap).
 pose(fit:=transitive _ _ _ _ (Walk.levels G 0 7 (envelope p q) ltac:(lia))fee).
 pose(width:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)space).
 pose(funded:=Guards.build G W R e _ raw inputs bank bounded space).
 unfold ProductRows.data in forms;cbn [ArithmeticClauseInvariant.formulas]in forms.
 eapply(Walk.run G e(wires a w Y)W(envelope p q)bank bounded space funded fee);[| |exact left|exact right|].
 - eapply(Seed.from_below G W R V H e _ (w 6)p _ raw dim bank width depth_room);
   [pull forms|pull forms|exact(RuleStorage.component [p;q] 0 G)|exact fit].
 - eapply(Seed.from_below G W R V H e _ (w 7)p _ raw dim bank width depth_room);
   [pull forms|pull forms|exact(RuleStorage.component [p;q] 0 G)|exact fit].
 - exact(Seed.literal _ _ _ _ _ _ _ raw bank width eqn(RuleStorage.component [p;q] 1 G)fit).
Qed.
End Node.
Print Assumptions at_rows.
Print Assumptions paid.

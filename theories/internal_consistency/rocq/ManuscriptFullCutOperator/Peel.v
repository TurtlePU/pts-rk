(** Peel one original typing conversion at its physical first child. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require Search ProductRows Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
From ManuscriptFullCutOperator Require Search Witness.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Lemma at_below G e p j T h
 (src:derives G(source e p j))(at_j:derives G(Eq j(ProductRows.goal e T)))
 (I:derives G(Search.task e p j))(dep:derives G(DepthView.below(e 2)(e 3)p h))(cap:derives G(Le h(e 8))):
 derives G(Witness.parts e).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ dep);intros J f k m lt hrow;rewrite Witness.parts_ren.
 pose proof(m _ I)as ih;rewrite Search.task_ren in ih.
 pose proof(m _ src)as tree;rewrite source_rename in tree.
 pose proof(m _ at_j)as label;cbn[rename_formula]in label;unfold ProductRows.goal in label;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in label.
 eapply(Search.read _ _ _ _ (rn f T) k ih tree label);[|exact hrow].
 exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ lt)(m _ cap)).
Qed.
Theorem conversion G e c r cs d D t A B s T h
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(M:derives G(Depth.model(e 2)(e 3)))
 (root:derives G(Eq(pair_term(tj d D t B)(pair_term r cs))c))
 (ls:derives G(fact(e 1)(Succ(e 0))Children[cs;codes[tj d D t A;ej d D A B(unary TSort s)]]))
 (dep:derives G(Depth.tree(e 2)(e 3)c h))(cap:derives G(Le h(e 8)))
 (eqj:derives G(Eq(tj d D t B)(ProductRows.goal e T)))
 (hist:derives G(ArithmeticInductionSyntax.before(property Search.invariant e)c)):derives G(Witness.parts e).
Proof.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eqj)as [d0 [D0 [t0 _]]].
 pose(align:=ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ d0 D0 t0 (eq_reflexivity _ A)).
 eapply(Children.open_list _ _ _ _ _ _ _ _ _ [tj d D t A;ej d D A B(unary TSort s)] _ _ raw M root ls dep).
 intros J f ps m len eqps rows;rewrite Witness.parts_ren.
 destruct(rows 0 ltac:(cbn;lia))as [tree [lt ht]].
 pose proof(m _ hist)as past;rewrite ArithmeticInductionSyntax.before_rename,property_rename in past.
 pose proof(prior _ Search.invariant (act f e)_ _ _ past lt tree)as ih;rewrite Search.at_proof in ih.
 pose proof(m _ align)as label;cbn[rename_formula]in label;rewrite !ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in label.
 cbn[nth]in ih,tree;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tree,ih.
 exact(at_below J (act f e) _ _ (rn f A)(rn f h) tree label ih ht(m _ cap)).
Qed.
Print Assumptions conversion.

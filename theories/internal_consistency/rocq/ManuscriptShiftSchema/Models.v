From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagInductionRules SubjectTags TagPackets Storage.
From ManuscriptShiftNodes Require Space Edges.
From ManuscriptShiftSchema Require Schema.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition models (e:env) :=
 And(SubjectTags.model(Storage.ceiling(e 1))(e 21))
 (And(SubjectTags.model(Storage.ceiling(e 5))(e 22))
 (And(Edges.graph(e 5)(e 6)(e 23)(e 24))(Le(Space.width(e 1)(e 5))(e 23)))).
Definition X := models Var.
Lemma applied e : subst_formula e X = models e.
Proof. unfold X,models;cbn [subst_formula];
 unfold SubjectTags.model,SubjectTags.table;rewrite !ArithmeticLeastModelSubstitution.least_subst, !ArithmeticHornModelSubstitution.relative_operator_subst;cbn [subst_term];rewrite !TagPackets.ceiling_sub;unfold Edges.graph;rewrite ArithmeticOffsetShiftProgram.model_subst;
 unfold Space.width, Space.fields,Workspace.price;
 cbn [subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst;cbn [subst_term];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Definition original G e (E:derives G(models e)):=and_left _ _ _ E.
Definition fresh G e (E:derives G(models e)):=and_left _ _ _(and_right _ _ _ E).
Definition graph G e (E:derives G(models e)):=and_left _ _ _(and_right _ _ _(and_right _ _ _ E)).
Definition room G e (E:derives G(models e)):=and_right _ _ _(and_right _ _ _(and_right _ _ _ E)).
Theorem table G e k d (E:derives G(models e))(kn:derives G(Le k(e 5)))(amt:derives G(Le d(e 5))):
 Edges.table G(e 1)(e 5)(e 6)(e 23)(e 24)k d.
Proof. constructor;[exact(graph _ _ E)|exact(room _ _ E)|exact kn|exact amt]. Qed.
Print Assumptions applied.

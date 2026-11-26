(** A single fixed candidate relation stores typed decorations for all
    original contexts and depths, including both sides of every binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticPositiveSyntax ArithmeticPositiveActions
 ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteFixedPoint ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornModelSubstitution ArithmeticHornInstanceSyntax ArithmeticLeastModelSubstitution
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedTypedMark ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedTypedMarkTable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
 ArithmeticFusedSelectedTypedMark.ArithmeticFusedSelectedTypedMark.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation repl:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation ss:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation liftX:=ArithmeticSelectedStampWitness.lift. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation least:=ArithmeticPositiveClosureSyntax.least.
Definition body X k s:=Either(clause X(Leaf false)k s)(Either(clause X(Leaf true)k s)
 (Either(clause X(Binder false)k s)(Either(clause X(Binder true)k s)(clause X Application k s)))).
Definition relation X k:=witnesses 19(width X)(body(liftX 19 X)(up 19 k)Var).
Definition operator X:=relation(sx S X)(Var 0).
Definition model X Z:=least(operator X)Z(Succ(size X)).
Definition point X k Z s:=formula_of(body X k s)Z(Succ(size X)).
Definition line X r k Z s:=formula_of(clause X r k s)Z(Succ(size X)).
Lemma body_ext X k s t(E:forall j,j<19->s j=t j):body X k s=body X k t.
Proof. unfold body;repeat rewrite(clause_ext _ _ _ s t E);reflexivity. Qed.
Lemma body_ren X k s f:rename f(body X k s)=body(sx f X)(rn f k)(act f s).
Proof. unfold body;cbn [rename];rewrite !clause_ren;reflexivity. Qed.
Lemma body_sub X k s f:substitute f(body X k s)=body(ss f X)(st f k)(repl f s).
Proof. unfold body;cbn [substitute];rewrite !clause_sub;reflexivity. Qed.
Lemma relation_ren X k f:rename f (relation X k)=relation (sx f X)(rn f k).
Proof.
 unfold relation;rewrite ArithmeticHornOperatorActions.witnesses_rename,body_ren,ArithmeticSelectedStampWitness.ren_lift,!up_rename.
 f_equal;apply body_ext;intro j;intro b;unfold act;cbn [rename_term];rewrite lift_many_before by exact b;reflexivity.
Qed.
Lemma relation_sub X k f:substitute f (relation X k)=relation (ss f X)(st f k).
Proof.
 unfold relation;rewrite ArithmeticHornModelSubstitution.witnesses_subst,body_sub,ArithmeticSelectedStampWitness.sub_lift,!lifted_up.
 f_equal;apply body_ext;intro j;intro b;apply lifts_before;exact b.
Qed.
Lemma operator_ren X f:rename (lift_rename f)(operator X)=operator (sx f X).
Proof. unfold operator;rewrite relation_ren,ArithmeticSelectedStampWitness.ren_shift,?rename_shift;reflexivity. Qed.
Lemma operator_inst X k:substitute (replace_zero k)(operator X)=relation X k.
Proof. unfold operator;rewrite relation_sub,ArithmeticSelectedStampWitness.sub_shift,?instantiate_shift_term;reflexivity. Qed.
Lemma bound X:bounded_expression (operator X).
Proof. apply witnesses_bounded;unfold body;repeat first[apply ArithmeticFusedSelectedTypedMark.bound|constructor]. Qed.
Lemma model_ren X Z f:rename_formula f (model X Z)=model (sx f X)(rn f Z).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,operator_ren;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Lemma point_ren X k Z s f:rename_formula f (point X k Z s)=point (sx f X)(rn f k)(rn f Z)(act f s).
Proof. unfold point;rewrite formula_rename,body_ren;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Lemma point_sub X k Z s f:subst_formula f (point X k Z s)=point (ss f X)(st f k)(st f Z)(repl f s).
Proof. unfold point;rewrite formula_subst,body_sub;cbn [subst_term];unfold size;rewrite key_sub;reflexivity. Qed.
Lemma point_ext X k Z s t (E:forall j,j<19->s j=t j):point X k Z s=point X k Z t.
Proof. unfold point;rewrite (body_ext _ _ _ _ E);reflexivity. Qed.
Theorem fresh G X:derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ(size X))) (model (sx S X)(Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator X)(Succ(size X))(bound X)) as v.
 unfold ArithmeticPositiveActions.insert in v;rewrite operator_ren in v.
 change (shift_term(Succ(size X))) with (Succ(rn S (size X))) in v;rewrite size_ren in v;exact v.
Qed.
Lemma unfold_relation X k Z:formula_of (relation X k) Z (Succ(size X))=
 exists_block 19 (width X)(point (liftX 19 X)(up 19 k)(up 19 Z)Var).
Proof. unfold relation,point;rewrite ArithmeticHornInstanceSyntax.witnesses_formula;unfold up;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Definition install G X Z k s (M:derives G (model X Z))(B:derives G (Le k(size X)))
 (rooms:forall j,j<19->derives G (Le (s j)(width X)))(P:derives G (point X k Z s)):
 derives G (ArithmeticFiniteComprehension.member Z k).
Proof.
 eapply imp_elim;[eapply (ArithmeticPositiveClosureSyntax.use_closed G (operator X));[eapply ArithmeticFiniteLeastRelation.least_closed;exact M|apply ArithmeticSuccessorDeductions.successor_monotone;exact B]|].
 rewrite operator_inst,unfold_relation.
 eapply (ArithmeticWitnessAssignments.witnesses G 19 (width X) _ s rooms).
 rewrite point_sub,ArithmeticSelectedStampWitness.assign_lift,!assign_up;erewrite point_ext;[exact P|intros j h;apply assign_before;exact h].
Defined.
Theorem open_bounded G X Z n D t T l out (M:derives G (model X Z))(E:derives G (row X Z n D t T l))
 (go:forall J f s,mv G J f->(forall i,i<19->derives J(Le(s i)(width(sx f X))))->derives J (point (sx f X)(rn f (key n D t T l))(rn f Z)s)->derives J (rename_formula f out)):derives G out.
Proof.
 pose (img:=ArithmeticFiniteFixedPoint.reverse G (operator X) Z (Succ(size X))(bound X) M).
 pose proof (ArithmeticFiniteFixedPoint.use_image G (operator X) Z Z (Succ(size X))(key n D t T l) img (and_left _ _ _ E)) as both.
 pose proof (ArithmeticLogicalDeductions.forward _ _ _ both (and_right _ _ _ E)) as value.
 unfold inst,ArithmeticFiniteFixedPoint.image in value;rewrite formula_subst,operator_inst,!instantiate_shift_term,unfold_relation in value.
 eapply eliminate;[|exact value];unfold raise;eapply (go _ (fun i=>19+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|intros i lim;apply under;exact(ArithmeticClauseAssignments.variable_bound 19(width X)G i lim)|apply here].
Qed.
Theorem open_row G X Z n D t T l out (M:derives G (model X Z))(E:derives G (row X Z n D t T l))
 (go:forall J f s,mv G J f->derives J (point (sx f X)(rn f (key n D t T l))(rn f Z)s)->derives J (rename_formula f out)):derives G out.
Proof. eapply open_bounded;[exact M|exact E|intros J f s m _;exact(go J f s m)]. Qed.
Definition choose G X r k Z s(H:derives G(line X r k Z s)):derives G(point X k Z s).
Proof. destruct r as [[]|[]|];first[apply or_left;exact H|apply or_right,or_left;exact H|apply or_right,or_right,or_left;exact H|
 apply or_right,or_right,or_right,or_left;exact H|apply or_right,or_right,or_right,or_right;exact H]. Qed.
Theorem at_rule G X Z r s(M:derives G(model X Z))(keyfits:derives G(Le(name r s)(size X)))
 (bounds:forall j,j<19->derives G(Le(s j)(width X)))(rule:derives G(line X r(name r s)Z s)):
 derives G(row X Z(s 17)(s 18)(term0 r s)(s 2)(mark r s)).
Proof. apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;exact keyfits|eapply install;[exact M|exact keyfits|exact bounds|apply choose with (r:=r);exact rule]]. Qed.
End ArithmeticFusedSelectedTypedMarkTable.
Print Assumptions ArithmeticFusedSelectedTypedMarkTable.at_rule.
Print Assumptions ArithmeticFusedSelectedTypedMarkTable.open_row.

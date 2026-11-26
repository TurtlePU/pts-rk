(** The finite relation of original typed application spines. Its single
    recursive premise refers to the actual operator's product and stamp.
    Closure installs the two cases, and the fixed point recovers them. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticPositiveSyntax ArithmeticPositiveActions
 ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteFixedPoint ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornModelSubstitution ArithmeticHornInstanceSyntax ArithmeticLeastModelSubstitution
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineTable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
 ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation repl:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation ss:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation liftX:=ArithmeticSelectedStampWitness.lift. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation least:=ArithmeticPositiveClosureSyntax.least.
Definition body X n D k (s:fs):=Both (Guard(check X n D k s))
 (Both (Either (Guard(Not(app_head (s 0))))(Reference (next s)))
       (Either (Guard(Not(app_head (s 1))))(Reference (key (s 1)(data s 0)(data s 12))))).
Definition relation X n D k:=witnesses 17 (width X)(body (liftX 17 X)(up 17 n)(up 17 D)(up 17 k) Var).
Definition operator X n D:=relation (sx S X)(shift_term n)(shift_term D)(Var 0).
Definition model X n D Z:=least (operator X n D) Z (Succ(size X)).
Definition point X n D k Z s:=formula_of (body X n D k s) Z (Succ(size X)).
Lemma body_ext X n D k s t (E:forall j,j<17->s j=t j):body X n D k s=body X n D k t.
Proof. unfold body,next,data;rewrite (check_ext _ _ _ _ _ _ E);repeat rewrite E by lia;reflexivity. Qed.
Lemma body_ren X n D k s f:rename f (body X n D k s)=body (sx f X)(rn f n)(rn f D)(rn f k)(act f s).
Proof. unfold body;cbn [rename rename_formula Not];rewrite check_ren,!app_ren,next_ren,key_ren;reflexivity. Qed.
Lemma body_sub X n D k s f:substitute f (body X n D k s)=body (ss f X)(st f n)(st f D)(st f k)(repl f s).
Proof. unfold body;cbn [substitute subst_formula Not];rewrite check_sub,!app_sub,next_sub,key_sub;reflexivity. Qed.
Lemma relation_ren X n D k f:rename f (relation X n D k)=relation (sx f X)(rn f n)(rn f D)(rn f k).
Proof.
 unfold relation;rewrite ArithmeticHornOperatorActions.witnesses_rename,body_ren,ArithmeticSelectedStampWitness.ren_lift,!up_rename.
 f_equal;apply body_ext;intro j;intro b;unfold act;cbn [rename_term];rewrite lift_many_before by exact b;reflexivity.
Qed.
Lemma relation_sub X n D k f:substitute f (relation X n D k)=relation (ss f X)(st f n)(st f D)(st f k).
Proof.
 unfold relation;rewrite ArithmeticHornModelSubstitution.witnesses_subst,body_sub,ArithmeticSelectedStampWitness.sub_lift,!lifted_up.
 f_equal;apply body_ext;intro j;intro b;apply lifts_before;exact b.
Qed.
Lemma operator_ren X n D f:rename (lift_rename f)(operator X n D)=operator (sx f X)(rn f n)(rn f D).
Proof. unfold operator;rewrite relation_ren,ArithmeticSelectedStampWitness.ren_shift,!rename_shift;reflexivity. Qed.
Lemma operator_inst X n D k:substitute (replace_zero k)(operator X n D)=relation X n D k.
Proof. unfold operator;rewrite relation_sub,ArithmeticSelectedStampWitness.sub_shift,!instantiate_shift_term;reflexivity. Qed.
Lemma bound X n D:bounded_expression (operator X n D).
Proof. apply witnesses_bounded;unfold body,check,app_head;repeat first [apply orig_bounded|apply exists_bounded|constructor]. Qed.
Lemma model_ren X n D Z f:rename_formula f (model X n D Z)=model (sx f X)(rn f n)(rn f D)(rn f Z).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,operator_ren;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Lemma point_ren X n D k Z s f:rename_formula f (point X n D k Z s)=point (sx f X)(rn f n)(rn f D)(rn f k)(rn f Z)(act f s).
Proof. unfold point;rewrite formula_rename,body_ren;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Lemma point_sub X n D k Z s f:subst_formula f (point X n D k Z s)=point (ss f X)(st f n)(st f D)(st f k)(st f Z)(repl f s).
Proof. unfold point;rewrite formula_subst,body_sub;cbn [subst_term];rewrite size_sub;reflexivity. Qed.
Lemma point_ext X n D k Z s t (E:forall j,j<17->s j=t j):point X n D k Z s=point X n D k Z t.
Proof. unfold point;rewrite (body_ext _ _ _ _ _ _ E);reflexivity. Qed.
Theorem fresh G X n D:derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ(size X))) (model (sx S X)(shift_term n)(shift_term D)(Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator X n D)(Succ(size X))(bound X n D)) as v.
 unfold ArithmeticPositiveActions.insert in v;rewrite operator_ren in v.
 change (shift_term(Succ(size X))) with (Succ(rn S (size X))) in v;rewrite size_ren in v;exact v.
Qed.
Lemma unfold_relation X n D k Z:formula_of (relation X n D k) Z (Succ(size X))=
 exists_block 17 (width X)(point (liftX 17 X)(up 17 n)(up 17 D)(up 17 k)(up 17 Z)Var).
Proof. unfold relation,point;rewrite ArithmeticHornInstanceSyntax.witnesses_formula;unfold up;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Definition install G X n D Z k s (M:derives G (model X n D Z))(B:derives G (Le k(size X)))
 (rooms:forall j,j<17->derives G (Le (s j)(width X)))(P:derives G (point X n D k Z s)):
 derives G (ArithmeticFiniteComprehension.member Z k).
Proof.
 eapply imp_elim;[eapply (ArithmeticPositiveClosureSyntax.use_closed G (operator X n D));[eapply ArithmeticFiniteLeastRelation.least_closed;exact M|apply ArithmeticSuccessorDeductions.successor_monotone;exact B]|].
 rewrite operator_inst,unfold_relation.
 eapply (ArithmeticWitnessAssignments.witnesses G 17 (width X) _ s rooms).
 rewrite point_sub,ArithmeticSelectedStampWitness.assign_lift,!assign_up;erewrite point_ext;[exact P|intros j h;apply assign_before;exact h].
Defined.
Theorem open_row G X n D Z t T l out (M:derives G (model X n D Z))(E:derives G (row X Z t T l))
 (go:forall J f s,mv G J f->derives J (point (sx f X)(rn f n)(rn f D)(rn f (key t T l))(rn f Z)s)->derives J (rename_formula f out)):derives G out.
Proof.
 pose (img:=ArithmeticFiniteFixedPoint.reverse G (operator X n D) Z (Succ(size X))(bound X n D) M).
 pose proof (ArithmeticFiniteFixedPoint.use_image G (operator X n D) Z Z (Succ(size X))(key t T l) img (and_left _ _ _ E)) as both.
 pose proof (ArithmeticLogicalDeductions.forward _ _ _ both (and_right _ _ _ E)) as value.
 unfold inst,ArithmeticFiniteFixedPoint.image in value;rewrite formula_subst,operator_inst,!instantiate_shift_term,unfold_relation in value.
 eapply eliminate;[|exact value];unfold raise;eapply (go _ (fun i=>17+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.
End ArithmeticFusedSelectedSpineTable.
Print Assumptions ArithmeticFusedSelectedSpineTable.fresh.
Print Assumptions ArithmeticFusedSelectedSpineTable.open_row.

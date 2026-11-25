(** The bounded induction property for composing a simultaneous replacement
    with a single substitution through a pair of related environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticRawReplacementProgram ArithmeticEnvironmentMapSetup ArithmeticFusedIndexedNestedRelation ArithmeticFusedIndexedNestedSetup.
Module ArithmeticFusedIndexedCompositionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module N:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module S0:=ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Module T:=ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Module R:=ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.
Definition checker P tab:=A.Parameters (N.base (S0.naturality P)) tab Zero.
Definition rel P tab d w E F:=A.related (checker P tab) d w E F.
Definition models P tab:=And (S0.conditions P) (A.conditions (checker P tab)).
Local Abbreviation rp P n E t x:=(T.raw P R.Replace [n;E;t;x]).
Local Abbreviation sub P d w h y:=(T.target P Substitute [d;w;h;y]).
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Definition fields P tab t n d w E F x h y:=And (Le d n) (And (rel P tab d w E F)
 (And (rp P n E t x) (And (rp P (Succ n) F t h) (sub P d w h y)))).
Definition point P tab t n d w E F x h y:=Imp (fields P tab t n d w E F x h y) (Eq y x).
Definition box P:=Add (S0.bound P) (S0.completion_bound P).
Definition at_code P tab t:=alls 8 (box P) (point (S0.up_parameters 8 P) (up 8 tab) (up 8 t)
 (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P tab:=at_code (S0.rename_parameters Datatypes.S P) (shift_term tab) (Var 0).
Lemma checker_ren P tab f:A.rename_parameters f (checker P tab)=checker (S0.rename_parameters f P) (rn f tab).
Proof. unfold checker;change (A.Parameters (ArithmeticEnvironmentMapSetup.rename_parameters f (N.base (S0.naturality P))) (rn f tab) Zero=checker (S0.rename_parameters f P) (rn f tab));rewrite <-N.base_rename,S0.naturality_rename;reflexivity. Qed.
Lemma checker_sub P tab f:A.subst_parameters f (checker P tab)=checker (S0.subst_parameters f P) (sb f tab).
Proof. unfold checker;change (A.Parameters (ArithmeticEnvironmentMapSetup.subst_parameters f (N.base (S0.naturality P))) (sb f tab) Zero=checker (S0.subst_parameters f P) (sb f tab));rewrite <-N.base_subst,S0.naturality_subst;reflexivity. Qed.
Lemma models_ren P tab f:rename_formula f (models P tab)=models (S0.rename_parameters f P) (rn f tab).
Proof. unfold models;cbn [rename_formula];rewrite S0.conditions_rename,A.cond_ren,checker_ren;reflexivity. Qed.
Lemma fields_ren P tab t n d w E F x h y f:rename_formula f (fields P tab t n d w E F x h y)=
 fields (S0.rename_parameters f P) (rn f tab) (rn f t) (rn f n) (rn f d) (rn f w) (rn f E) (rn f F) (rn f x) (rn f h) (rn f y).
Proof. unfold fields,rel;cbn [rename_formula];rewrite A.rel_ren,checker_ren,!T.raw_rename,T.target_rename;reflexivity. Qed.
Lemma fields_sub P tab t n d w E F x h y f:subst_formula f (fields P tab t n d w E F x h y)=
 fields (S0.subst_parameters f P) (sb f tab) (sb f t) (sb f n) (sb f d) (sb f w) (sb f E) (sb f F) (sb f x) (sb f h) (sb f y).
Proof. unfold fields,rel;cbn [subst_formula];rewrite A.rel_sub,checker_sub,!T.raw_subst,T.target_subst;reflexivity. Qed.
Lemma point_ren P tab t n d w E F x h y f:rename_formula f (point P tab t n d w E F x h y)=
 point (S0.rename_parameters f P) (rn f tab) (rn f t) (rn f n) (rn f d) (rn f w) (rn f E) (rn f F) (rn f x) (rn f h) (rn f y).
Proof. unfold point;cbn [rename_formula];rewrite fields_ren;reflexivity. Qed.
Lemma point_sub P tab t n d w E F x h y f:subst_formula f (point P tab t n d w E F x h y)=
 point (S0.subst_parameters f P) (sb f tab) (sb f t) (sb f n) (sb f d) (sb f w) (sb f E) (sb f F) (sb f x) (sb f h) (sb f y).
Proof. unfold point;cbn [subst_formula];rewrite fields_sub;reflexivity. Qed.
Lemma at_ren P tab t f:rename_formula f (at_code P tab t)=at_code (S0.rename_parameters f P) (rn f tab) (rn f t).
Proof. unfold at_code,box;rewrite all_block_rename,point_ren,S0.up_parameters_rename,!up_rename;cbn [rename_term];rewrite S0.bound_rename;reflexivity. Qed.
Lemma at_sub P tab t f:subst_formula f (at_code P tab t)=at_code (S0.subst_parameters f P) (sb f tab) (sb f t).
Proof. unfold at_code,box;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,S0.up_parameters_subst,!lifted_up;cbn [subst_term];rewrite S0.bound_subst;reflexivity. Qed.
Lemma property_inst P tab t:inst t (property P tab)=at_code P tab t.
Proof. unfold inst,property;rewrite at_sub,S0.parameters_inst,ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma property_ren P tab f:rename_formula (lift_rename f) (property P tab)=property (S0.rename_parameters f P) (rn f tab).
Proof. unfold property;rewrite at_ren,S0.parameters_shift,rename_shift;reflexivity. Qed.
Lemma past_property P tab:past (property P tab)=before (property (S0.rename_parameters Datatypes.S P) (shift_term tab)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Lemma at_bounded P tab t:bounded (at_code P tab t).
Proof. unfold at_code,point,fields;apply alls_bounded;repeat first[apply bounded_imp|apply bounded_and|constructor|apply ArithmeticFusedIndexedNestedRelation.fact_bounded|apply T.raw_bounded|apply T.target_bounded|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Definition prior G P tab t a (ih:derives G (before (property P tab) t)) (lt0:derives G (Le (Succ a) t)):derives G (at_code P tab a).
Proof. pose proof (use_row G _ t a ih lt0) as h;rewrite property_inst in h;exact h. Defined.
Definition use_at G P tab t n d w E F x h y (ih:derives G (at_code P tab t)) (g:derives G (fields P tab t n d w E F x h y)):
 derives G (Eq y x).
Proof.
 pose (a:=fun i=>nth i [y;h;x;F;E;w;d;n] Zero). pose (left:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ g))).
 pose (right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ g)))).
 pose (one:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ g)))).
 assert (s0:derives G (Le (S0.bound P) (box P))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (s1:derives G (Le (S0.completion_bound P) (box P))) by apply ArithmeticDigitBounds.extend_left.
 assert (fit:forall i,i<8->derives G (Le (a i) (box P))).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] hi;try lia;cbn [a nth].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [d;w;h;y] 3 one)|exact s1].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Succ n;F;t;h] 3 right)|exact s0].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;E;t;x] 3 left)|exact s0].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Succ n;F;t;h] 1 right)|exact s0].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;E;t;x] 1 left)|exact s0].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [d;w;h;y] 1 one)|exact s1].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [d;w;h;y] 0 one)|exact s1].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;E;t;x] 0 left)|exact s0].
 }
 pose proof (ArithmeticUniversalBlocks.assigned 8 G _ _ a fit ih) as take;rewrite point_sub,S0.parameters_assign,!assign_up in take.
 exact (imp_elim _ _ _ take g).
Defined.
End ArithmeticFusedIndexedCompositionSyntax.
Print Assumptions ArithmeticFusedIndexedCompositionSyntax.use_at.

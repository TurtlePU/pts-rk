(** Query the compared environment lists at a fixed index of the compact worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticFusedIndexedNestedSetup ArithmeticDigitBounds ArithmeticAdditionCancellation StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.
Module ArithmeticFusedIndexedNestedLookupSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Local Abbreviation rel:=A.related.

Definition get P E i x:=ArithmeticCheckerFacts.fact (worker_table (A.core P)) (Succ (worker_bound (A.core P))) (slot EnvGet) [E;i;x].
Definition single P d u h y:=ArithmeticCheckerFacts.fact (completion_table (A.core P)) (Succ (completion_bound (A.core P))) Substitute [d;u;h;y].
Definition fields P i d u E F x h y:=And (rel P d u E F) (And (get P E i x) (And (get P F i h) (single P d u h y))).
Definition point P i d u E F x h y:=Imp (fields P i d u E F x h y) (Eq y x).
Definition at_code P i:=alls 7 (A.box P) (point (A.up_parameters 7 P) (up 7 i) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (A.rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P i d u E F x h y:bounded (point P i d u E F x h y).
Proof. unfold point,fields;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma at_bounded P i:bounded (at_code P i). Proof. apply alls_bounded,point_bounded. Qed.
Lemma fields_ren P i d u E F x h y f:rename_formula f (fields P i d u E F x h y)=fields (A.rename_parameters f P) (rename_term f i) (rename_term f d) (rename_term f u) (rename_term f E) (rename_term f F) (rename_term f x) (rename_term f h) (rename_term f y).
Proof. unfold fields,get,single;cbn [rename_formula];rewrite A.rel_ren,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_rename P i d u E F x h y f:rename_formula f (point P i d u E F x h y)=point (A.rename_parameters f P) (rename_term f i) (rename_term f d) (rename_term f u) (rename_term f E) (rename_term f F) (rename_term f x) (rename_term f h) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite fields_ren;reflexivity. Qed.
Lemma fields_sub P i d u E F x h y f:subst_formula f (fields P i d u E F x h y)=fields (A.subst_parameters f P) (subst_term f i) (subst_term f d) (subst_term f u) (subst_term f E) (subst_term f F) (subst_term f x) (subst_term f h) (subst_term f y).
Proof. unfold fields,get,single;cbn [subst_formula];rewrite A.rel_sub,!ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_subst P i d u E F x h y f:subst_formula f (point P i d u E F x h y)=point (A.subst_parameters f P) (subst_term f i) (subst_term f d) (subst_term f u) (subst_term f E) (subst_term f F) (subst_term f x) (subst_term f h) (subst_term f y).
Proof. unfold point;cbn [subst_formula];rewrite fields_sub;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (A.rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,A.up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E s : subst_formula s (at_code P E)=at_code (A.subst_parameters s P) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,A.up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,A.parameters_inst;reflexivity. Qed.

Lemma property_next P:subst_formula next_subst (property P)=at_code (A.rename_parameters Datatypes.S P) (Succ (Var 0)).
Proof.
 unfold property;rewrite at_subst;cbn [subst_term next_subst];f_equal.
 unfold A.rename_parameters,A.subst_parameters;rewrite A.action_comp;apply A.action_ext;intro x;apply next_shift.
Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition use_at G P i d u E F x h y (prior:derives G (at_code P i)) (g:derives G (fields P i d u E F x h y)):
 derives G (Eq y x).
Proof.
 pose (a:=fun z=>nth z [y;h;x;F;E;u;d] Zero).
 pose (ss:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ g))).
 pose (left:=and_left _ _ _ (and_right _ _ _ g)).
 pose (right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ g))).
 assert (sm:derives G (Le (A.width P) (A.box P))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (lg:derives G (Le (completion_bound (A.core P)) (A.box P))) by apply ArithmeticDigitBounds.extend_left.
 assert (fit:forall z,z<7->derives G (Le (a z) (A.box P))).
 { intros [|[|[|[|[|[|[|z]]]]]]] hz;try lia;unfold a;cbn [nth].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute [d;u;h;y] 3 ss)|exact lg].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ (slot EnvGet) [F;i;h] 2 right)|exact sm].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ (slot EnvGet) [E;i;x] 2 left)|exact sm].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ (slot EnvGet) [F;i;h] 0 right)|exact sm].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ (slot EnvGet) [E;i;x] 0 left)|exact sm].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute [d;u;h;y] 1 ss)|exact lg].
   - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute [d;u;h;y] 0 ss)|exact lg]. }
 pose proof (assigned 7 G (A.box P) _ a fit prior) as m;rewrite point_subst,A.parameters_assign,assign_up in m;exact (imp_elim _ _ _ m g).
Defined.
End ArithmeticFusedIndexedNestedLookupSyntax.
Print Assumptions ArithmeticFusedIndexedNestedLookupSyntax.use_at.

(** Internal induction on the source environment code; all changing fields are bounded by the fixed compact and completion carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticFusedIndexedNestedSetup ArithmeticDigitBounds ArithmeticAdditionCancellation StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.
Module ArithmeticFusedIndexedNestedLiftSyntax.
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
Definition fields P E k w F X Z v:=And (Le (Succ k) (A.width P)) (And (rel P k w E F)
 (And (envshift (A.core P) E X) (And (envshift (A.core P) F Z) (shifted (A.core P) Zero w v)))).
Definition point P E k w F X Z v:=Imp (fields P E k w F X Z v) (rel P (Succ k) v X Z).
Definition at_code P E:=alls 6 (A.box P) (point (A.up_parameters 6 P) (up 6 E) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (A.rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E k w F X Z v:bounded (point P E k w F X Z v).
Proof. unfold point,fields;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma at_bounded P E:bounded (at_code P E). Proof. apply alls_bounded,point_bounded. Qed.
Lemma fields_ren P E k w F X Z v f:rename_formula f (fields P E k w F X Z v)=fields (A.rename_parameters f P) (rename_term f E) (rename_term f k) (rename_term f w) (rename_term f F) (rename_term f X) (rename_term f Z) (rename_term f v).
Proof. unfold fields;cbn [rename_formula];rewrite A.rel_ren,!envshift_rename,shifted_rename;reflexivity. Qed.
Lemma point_rename P E k w F X Z v f:rename_formula f (point P E k w F X Z v)=point (A.rename_parameters f P) (rename_term f E) (rename_term f k) (rename_term f w) (rename_term f F) (rename_term f X) (rename_term f Z) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite fields_ren,A.rel_ren;reflexivity. Qed.
Lemma fields_sub P E k w F X Z v f:subst_formula f (fields P E k w F X Z v)=fields (A.subst_parameters f P) (subst_term f E) (subst_term f k) (subst_term f w) (subst_term f F) (subst_term f X) (subst_term f Z) (subst_term f v).
Proof. unfold fields;cbn [subst_formula];rewrite A.rel_sub,!envshift_subst,shifted_subst;reflexivity. Qed.
Lemma point_subst P E k w F X Z v f:subst_formula f (point P E k w F X Z v)=point (A.subst_parameters f P) (subst_term f E) (subst_term f k) (subst_term f w) (subst_term f F) (subst_term f X) (subst_term f Z) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite fields_sub,A.rel_sub;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (A.rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,A.up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E s : subst_formula s (at_code P E)=at_code (A.subst_parameters s P) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,A.up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,A.parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (A.rename_parameters f P).
Proof. unfold property;rewrite at_rename,A.parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (A.rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E a (HP:derives G (before (property P) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.

Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition use_at G P E k w F X Z v (prior:derives G (at_code P E)) (g:derives G (fields P E k w F X Z v)):
 derives G (rel P (Succ k) v X Z).
Proof.
 pose (a:=fun i=>nth i [v;Z;X;F;w;k] Zero).
 pose (ss:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ g)))).
 assert (small:derives G (Le (A.width P) (A.box P))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (large:derives G (Le (completion_bound (A.core P)) (A.box P))) by apply ArithmeticDigitBounds.extend_left.
 assert (fit:forall i,i<6->derives G (Le (a i) (A.box P))).
 { intros [|[|[|[|[|[|i]]]]]] hi;try lia;unfold a;cbn [nth].
   - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [Zero;w;v] 2 ss)|exact large].
   - eapply transitive;[eapply (env_field _ _ F Z 1);field g|exact small].
   - eapply transitive;[eapply (env_field _ _ E X 1);field g|exact small].
   - eapply transitive;[eapply (env_field _ _ F Z 0);field g|exact small].
   - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [Zero;w;v] 1 ss)|exact large].
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor;field g|exact small]. }
 pose proof (assigned 6 G (A.box P) _ a fit prior) as s.
 rewrite point_subst,A.parameters_assign,assign_up in s;exact (imp_elim _ _ _ s g).
Defined.
End ArithmeticFusedIndexedNestedLiftSyntax.
Print Assumptions ArithmeticFusedIndexedNestedLiftSyntax.use_at.

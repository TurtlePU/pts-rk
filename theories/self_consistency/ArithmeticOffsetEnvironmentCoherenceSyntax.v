(** Bounded induction invariant comparing adjacent pointwise offset maps, with an explicit target query cover. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds.
Module ArithmeticOffsetEnvironmentCoherenceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition envshift P E F:=fact (target_table P) (Succ (target_bound P)) (slot EnvShift) [E;F].
Lemma envshift_rename P E F f : rename_formula f (envshift P E F)=envshift (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold envshift;rewrite fact_rename;reflexivity. Qed.
Lemma envshift_subst P E F f : subst_formula f (envshift P E F)=envshift (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold envshift;rewrite fact_subst;reflexivity. Qed.
Definition cover P:=Le (query EnvShift [map_bound P;map_bound P]) (target_bound P).
Lemma cover_rename P f : rename_formula f (cover P)=cover (rename_parameters f P).
Proof. unfold cover,query;cbn [rename_formula];rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition map_field G P d E F j (H:derives G (mapped P d E F)) : derives G (Le (nth j [d;E;F] Zero) (map_bound P)).
Proof. apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) Context [d;E;F] j H). Defined.
Definition head_bound G P E F (HC:derives G (cover P)) (HE:derives G (Le E (map_bound P))) (HF:derives G (Le F (map_bound P))) : derives G (Le (query EnvShift [E;F]) (target_bound P)).
Proof. eapply transitive;[|exact HC].
 apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact HE|];apply pair_monotone;[exact HF|apply reflexive]. Defined.
Definition point P E d F H:=Imp (mapped P d E F) (Imp (mapped P (Succ d) E H) (envshift P F H)).
Definition at_code P E:=alls 3 (map_bound P) (point (up_parameters 3 P) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E d F H : bounded (point P E d F H).
Proof. unfold point;repeat apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E d F H f : rename_formula f (point P E d F H)=point (rename_parameters f P) (rename_term f E) (rename_term f d) (rename_term f F) (rename_term f H).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !mapped_rename,envshift_rename;reflexivity. Qed.
Lemma point_subst P E d F H f : subst_formula f (point P E d F H)=point (subst_parameters f P) (subst_term f E) (subst_term f d) (subst_term f F) (subst_term f H).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !mapped_subst,envshift_subst;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E f : subst_formula f (at_code P E)=at_code (subst_parameters f P) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E a (HP:derives G (before (property P) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P E d F H (HP:derives G (at_code P E)) (HF:derives G (mapped P d E F)) (HH:derives G (mapped P (Succ d) E H)) : derives G (envshift P F H).
Proof.
 pose (a:=fun z=>match z with 0=>H|1=>F|_=>d end).
 assert (HA:forall z,z<3->derives G (Le (a z) (map_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold a.
   - exact (map_field G P (Succ d) E H 2 HH).
   - exact (map_field G P d E F 2 HF).
   - exact (map_field G P d E F 0 HF). }
 pose proof (assigned 3 G (map_bound P) _ a HA HP) as K;rewrite point_subst,parameters_assign,assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HF) HH).
Defined.
End ArithmeticOffsetEnvironmentCoherenceSyntax.
Print Assumptions ArithmeticOffsetEnvironmentCoherenceSyntax.use_at.

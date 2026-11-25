(** Bounded source-code invariant for original EnvShift compatibility with append. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds.
Module ArithmeticEnvironmentAppendShiftSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition envshift P E F:=fact (target_table P) (Succ (target_bound P)) (slot EnvShift) [E;F].
Lemma envshift_rename P E F f : rename_formula f (envshift P E F)=envshift (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold envshift;rewrite fact_rename;reflexivity. Qed.
Lemma envshift_subst P E F f : subst_formula f (envshift P E F)=envshift (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold envshift;rewrite fact_subst;reflexivity. Qed.
Definition cover P:=Le (query EnvShift [append_bound P;append_bound P]) (target_bound P).
Lemma cover_rename P f : rename_formula f (cover P)=cover (rename_parameters f P).
Proof. unfold cover,query;cbn [rename_formula];rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition append_field G P E I F j (H:derives G (appended P E I F)) : derives G (Le (nth j [E;I;F] Zero) (append_bound P)).
Proof. apply reflects;exact (field_bound G (append_table P) (Succ (append_bound P)) Lookup [E;I;F] j H). Defined.
Definition head_bound G P E F (HC:derives G (cover P)) (HE:derives G (Le E (append_bound P))) (HF:derives G (Le F (append_bound P))) : derives G (Le (query EnvShift [E;F]) (target_bound P)).
Proof. eapply transitive;[|exact HC].
 apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact HE|];apply pair_monotone;[exact HF|apply reflexive]. Defined.
Definition point P I E F Q J H:=Imp (appended P E I F) (Imp (envshift P E Q) (Imp (envshift P I J) (Imp (appended P Q J H) (envshift P F H)))).
Definition at_code P I:=alls 5 (append_bound P) (point (up_parameters 5 P) (up 5 I) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P I E F Q J H : bounded (point P I E F Q J H).
Proof. unfold point;repeat apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P I : bounded (at_code P I).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P I E F Q J H f : rename_formula f (point P I E F Q J H)=point (rename_parameters f P) (rename_term f I) (rename_term f E) (rename_term f F) (rename_term f Q) (rename_term f J) (rename_term f H).
Proof. unfold point;cbn [rename_formula];rewrite !appended_rename,!envshift_rename;reflexivity. Qed.
Lemma point_subst P I E F Q J H f : subst_formula f (point P I E F Q J H)=point (subst_parameters f P) (subst_term f I) (subst_term f E) (subst_term f F) (subst_term f Q) (subst_term f J) (subst_term f H).
Proof. unfold point;cbn [subst_formula];rewrite !appended_subst,!envshift_subst;reflexivity. Qed.
Lemma at_rename P I f : rename_formula f (at_code P I)=at_code (rename_parameters f P) (rename_term f I).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P I f : subst_formula f (at_code P I)=at_code (subst_parameters f P) (subst_term f I).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P I : inst I (property P)=at_code P I.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P I a (HP:derives G (before (property P) I)) (HA:derives G (Le (Succ a) I)) : derives G (at_code P a).
Proof. pose proof (use_row G _ I a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P I E F Q J H (HP:derives G (at_code P I)) (HF:derives G (appended P E I F))
 (HX:derives G (envshift P E Q)) (HY:derives G (envshift P I J)) (HH:derives G (appended P Q J H)) : derives G (envshift P F H).
Proof.
 pose (a:=fun z=>match z with 0=>H|1=>J|2=>Q|3=>F|_=>E end).
 assert (HA:forall z,z<5->derives G (Le (a z) (append_bound P))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
   - exact (append_field G P Q J H 2 HH).
   - exact (append_field G P Q J H 1 HH).
   - exact (append_field G P Q J H 0 HH).
   - exact (append_field G P E I F 2 HF).
   - exact (append_field G P E I F 0 HF). }
 pose proof (assigned 5 G (append_bound P) _ a HA HP) as K;rewrite point_subst,parameters_assign,assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K HF) HX) HY) HH).
Defined.
End ArithmeticEnvironmentAppendShiftSyntax.
Print Assumptions ArithmeticEnvironmentAppendShiftSyntax.use_at.

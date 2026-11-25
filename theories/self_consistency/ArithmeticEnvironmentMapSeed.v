(** Every actual EnvShift supplies the cutoff-zero pointwise map. Complete
    bounded source-code induction constructs map membership, including its head. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.
Module ArithmeticEnvironmentMapSeed.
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
Definition point P E F:=Imp (envshift P E F) (mapped P Zero E F).
Definition at_code P E:=alls 1 (worker_bound P) (point (up_parameters 1 P) (up 1 E) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E F : bounded (point P E F).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E F f : rename_formula f (point P E F)=point (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite envshift_rename,mapped_rename;reflexivity. Qed.
Lemma point_subst P E F s : subst_formula s (point P E F)=point (subst_parameters s P) (subst_term s E) (subst_term s F).
Proof. unfold point;cbn [subst_formula];rewrite envshift_subst,mapped_subst;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E s : subst_formula s (at_code P E)=at_code (subst_parameters s P) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E a (HP:derives G (before (property P) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P E F (HP:derives G (at_code P E)) (HF:derives G (envshift P E F)) : derives G (mapped P Zero E F).
Proof.
 pose proof (assigned 1 G (worker_bound P) _ (fun _=>F) (fun z _=>env_field G P E F 1 HF) HP) as H.
 rewrite point_subst,parameters_assign,assign_up in H;exact (imp_elim _ _ _ H HF).
Defined.
Definition empty_step G P E F (HM:derives G (conditions P)) (HF:derives G (envshift P E F)) :
 branch shift_empty G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
  (query EnvShift [E;F]) (mapped P Zero E F).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>
  pose proof (argument C shift_empty (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvShift)
   [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C shift_empty (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvShift)
   [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HO end.
 cbn [nth local_count] in HE,HO;unfold up in HE,HO;rewrite term_identity in HE,HO.
 eapply transport;[|eapply (empty _ P Zero);[apply under;exact HM|apply zero|]].
 - split;[apply eq_reflexivity|split;[exact HE|split;[exact HO|exact tt]]].
 - eapply left_equality;[apply symmetry;exact HE|apply under;exact (env_field G P E F 0 HF)].
Defined.
Definition extension_step G P E F (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HF:derives G (envshift P E F)) :
 branch shift_extension G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
  (query EnvShift [E;F]) (mapped P Zero E F).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (worker_bound P) G _ HF) as PF;unfold raise in PF;rewrite envshift_rename in PF.
 unfold branch,raise;rewrite mapped_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
  pose proof (argument C shift_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvShift)
   [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C shift_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvShift)
   [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HO;
  pose proof (recursive_premise C shift_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query EnvShift [E;F])
   0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
  pose proof (external_premise C shift_extension (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (query EnvShift [E;F])
   0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
 cbn [nth] in HE,HO.
 eapply transport;[|eapply (extension _ (up_parameters 4 P) Zero);[apply under;exact PM|apply zero| | | |]].
 - split;[apply eq_reflexivity|split;[exact HE|split;[exact HO|exact tt]]].
 - eapply left_equality;[apply symmetry;exact HE|eapply (env_field _ (up_parameters 4 P) _ _ 0);apply under;exact PF].
 - eapply left_equality;[apply symmetry;exact HO|eapply (env_field _ (up_parameters 4 P) _ _ 1);apply under;exact PF].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]|exact HX].
 - eapply export;[apply under;exact PM|exact HS].
Defined.
Definition point_step G P E F (HM:derives G (conditions P))
 (HP:derives G (before (property P) E)) (HF:derives G (envshift P E F)) : derives G (mapped P Zero E F).
Proof. eapply (ArithmeticHereditaryFacts.cases G EnvShift);[|exact (worker_model G P HM)|exact HF].
 split;[exact (empty_step G P E F HM HF)|split;[exact (extension_step G P E F HM HP HF)|exact tt]]. Defined.
Definition at_step G P E (HM:derives G (conditions P)) (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (point_step _ (up_parameters 1 P));[apply under;exact PM|apply under;exact PP|apply here].
Defined.
Definition all_maps G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition from_shift G P E F (HM:derives G (conditions P)) (HF:derives G (envshift P E F)) : derives G (mapped P Zero E F).
Proof. pose proof (all_elim G _ E (all_maps G P HM)) as HP;rewrite property_inst in HP;exact (use_at G P E F HP HF). Defined.
End ArithmeticEnvironmentMapSeed.
Print Assumptions ArithmeticEnvironmentMapSeed.all_maps.
Print Assumptions ArithmeticEnvironmentMapSeed.from_shift.

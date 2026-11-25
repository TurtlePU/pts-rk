(** Construct both enlarged tables and the application-lifted head path.
    The field/query carrier is polynomial in the original three carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions
 ArithmeticHeadPathProgram ArithmeticNormalizedModelExistence ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds
 ArithmeticHeadApplicationSetup ArithmeticHeadApplicationSyntax ArithmeticHeadApplication.
Module ArithmeticHeadApplicationModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticHeadApplicationParameters.ArithmeticHeadApplicationParameters
 ArithmeticHeadApplicationBounds.ArithmeticHeadApplicationBounds
 ArithmeticHeadApplicationSetup.ArithmeticHeadApplicationSetup
 ArithmeticHeadApplicationSyntax.ArithmeticHeadApplicationSyntax.
Definition instance P D K:=HeadApplicationParameters (source_bound P) (source_table P) (base_table P) (base_bound P)
 (path_bound P) (path_table P) D K.
Definition storage P:=capacity (Succ (limit P)).
Definition point P n t j u x D K:=And (target_normal_model_f (instance P D K))
 (And (target_path_model_f (instance P D K)) (output (instance P D K) n t j u x)).
Definition package P n t j u x:=exists_block 2 (storage P)
 (point (up_parameters 2 P) (up 2 n) (up 2 t) (up 2 j) (up 2 u) (up 2 x) (Var 1) (Var 0)).
Lemma point_bounded P n t j u x D K : bounded (point P n t j u x D K).
Proof. apply bounded_and;[apply target_normal_model_bounded|apply bounded_and;[apply target_path_model_bounded|apply output_bounded]]. Qed.
Lemma package_bounded P n t j u x : bounded (package P n t j u x).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma instance_rename P D K f : rename_parameters f (instance P D K)=instance (rename_parameters f P) (rename_term f D) (rename_term f K).
Proof. reflexivity. Qed.
Lemma storage_rename P f : rename_term f (storage P)=storage (rename_parameters f P).
Proof. unfold storage,capacity;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma point_rename P n t j u x D K f : rename_formula f (point P n t j u x D K)=point (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f x) (rename_term f D) (rename_term f K).
Proof. unfold point;cbn [rename_formula];rewrite target_normal_model_rename,target_path_model_rename,output_rename,instance_rename;reflexivity. Qed.
Lemma instance_subst P D K f : subst_parameters f (instance P D K)=instance (subst_parameters f P) (subst_term f D) (subst_term f K).
Proof. reflexivity. Qed.
Lemma storage_subst P f : subst_term f (storage P)=storage (subst_parameters f P).
Proof. unfold storage,capacity;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Lemma point_subst P n t j u x D K f : subst_formula f (point P n t j u x D K)=point (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f x) (subst_term f D) (subst_term f K).
Proof. unfold point;cbn [subst_formula];rewrite target_normal_model_subst,target_path_model_subst,output_subst,instance_subst;reflexivity. Qed.
Lemma package_rename P n t j u x f : rename_formula f (package P n t j u x)=package (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f x).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst P n t j u x f : subst_formula f (package P n t j u x)=package (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f x).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G P n t j u x D K (BD:derives G (Le D (storage P))) (BK:derives G (Le K (storage P)))
 (HM:derives G (point P n t j u x D K)) : derives G (package P n t j u x).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>K|_=>D end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];exact HM.
Defined.
Definition ready G P D K (MT:derives G (normal_model_f P)) (MH:derives G (path_model_f P))
 (MD:derives G (target_normal_model_f (instance P D K))) (MK:derives G (target_path_model_f (instance P D K))) :
 derives G (conditions (instance P D K)).
Proof. unfold conditions;apply and_intro;[exact MT|apply and_intro;[exact MH|apply and_intro;
 [exact MD|apply and_intro;[exact MK|apply eq_reflexivity]]]]. Defined.
Definition after_normal G P n t j u x D
 (MT:derives G (normal_model_f P)) (MH:derives G (path_model_f P))
 (HF:derives G (source P n t j u)) (HX:derives G (scope P n x))
 (MD:derives G (target_normal_model_f (instance P D Zero)))
 (BD:derives G (Le D (storage P))) : derives G (package P n t j u x).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite normal_model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite path_model_rename in PH;cbn [rename_term] in PH.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite source_rename in PF;cbn [rename_term] in PF.
 pose proof (renaming _ _ Datatypes.S HX) as PX;rewrite scope_rename in PX;cbn [rename_term] in PX.
 pose proof (renaming _ _ Datatypes.S MD) as PD;rewrite target_normal_model_rename,instance_rename in PD;cbn [rename_term] in PD.
 pose proof (renaming _ _ Datatypes.S BD) as PB;cbn [rename_formula] in PB;rewrite storage_rename in PB.
 pose proof (ArithmeticHeadPathProgram.exists_model G (limit P) D (Succ (limit P))) as HE.
 unfold BEx,shift_term,capacity in HE;cbn [rename_term] in HE;rewrite !limit_rename in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce;[apply under;exact PB|eapply and_left;apply here|].
 apply and_intro;[apply under;exact PD|apply and_intro;[eapply and_right;apply here|]].
 eapply ArithmeticHeadApplication.construct.
 - eapply ready;[apply under;exact PT|apply under;exact PH|apply under;exact PD|eapply and_right;apply here].
 - apply under;exact PF.
 - apply under;exact PX.
Defined.
Definition construct G P n t j u x
 (MT:derives G (normal_model_f P)) (MH:derives G (path_model_f P))
 (HF:derives G (source P n t j u)) (HX:derives G (scope P n x)) : derives G (package P n t j u x).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite normal_model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite path_model_rename in PH;cbn [rename_term] in PH.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite source_rename in PF;cbn [rename_term] in PF.
 pose proof (renaming _ _ Datatypes.S HX) as PX;rewrite scope_rename in PX;cbn [rename_term] in PX.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (limit P) (base_table P) (Succ (base_bound P)) (Succ (limit P))) as HE.
 unfold BEx,shift_term,capacity in HE;cbn [rename_term] in HE;rewrite !limit_rename in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply after_normal;[apply under;exact PT|apply under;exact PH|apply under;exact PF|apply under;exact PX|
 eapply and_right;apply here|eapply and_left;apply here].
Defined.
End ArithmeticHeadApplicationModels.
Print Assumptions ArithmeticHeadApplicationModels.construct.

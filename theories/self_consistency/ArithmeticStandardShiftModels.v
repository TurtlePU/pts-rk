(** Construct both new tables and both endpoint insertion witnesses.
    Only existing original models, their literal scope capacity, a scoped
    target and the accepted source reduction are required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticFiniteSetActions ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax
 ArithmeticStandardShiftModelSyntax ArithmeticStandardShiftWitnesses.
Module ArithmeticStandardShiftModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticStandardShiftSetup.ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.ArithmeticStandardShiftSyntax ArithmeticStandardShiftModelSyntax.ArithmeticStandardShiftModelSyntax.
Definition preconditions P:=And (insertion_conditions_f P) (And (source_path_f P) (And (source_standard_f P) (scope_capacity_f P))).
Lemma preconditions_rename P f : rename_formula f (preconditions P)=preconditions (rename_parameters f P).
Proof. unfold preconditions;cbn [rename_formula];rewrite insertion_conditions_rename,source_path_rename,source_standard_rename,scope_capacity_rename;reflexivity. Qed.
Definition ready G P H D (HM:derives G (preconditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_limit P) (out_aux P) (Succ (out_aux_bound P)) H))
 (MD:derives G (ArithmeticStandardProgram.model (standard_limit P) H (Succ (path_limit P)) D)) : derives G (conditions (instance P H D)).
Proof.
 unfold conditions;apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[exact MH|apply and_intro;[exact MD|]].
 apply and_intro;[apply ArithmeticOrderDeductions.reflexive|apply and_intro;[apply ArithmeticOrderDeductions.reflexive|]].
 apply and_intro;[eapply and_right;eapply and_right;eapply and_right;exact HM|apply eq_reflexivity].
Defined.
Definition after_path G P n k t j u H
 (HM:derives G (preconditions P))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u))
 (MH:derives G (ArithmeticHeadPathProgram.model (path_limit P) (out_aux P) (Succ (out_aux_bound P)) H))
 (BH:derives G (Le H (storage P))) : derives G (package P n k t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite preconditions_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;cbn [rename_formula] in PHF;rewrite source_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;cbn [rename_formula] in PMH;rewrite ArithmeticHeadPathProgram.model_rename,path_limit_rename in PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_term] in PBH.
 pose proof (ArithmeticStandardProgram.exists_model G (standard_limit P) H (Succ (path_limit P))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !path_limit_rename,!standard_limit_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticStandardShiftWitnesses.construct _ (rename_parameters Datatypes.S P));[|apply under;exact PBH| |apply under;exact PHK|apply under;exact PHS|apply under;exact PHF].
 - eapply ready;[apply under;exact PHM|apply under;exact PMH|eapply and_right;apply here].
 - eapply ArithmeticStandardShiftWitnesses.standard_storage;eapply and_left;apply here.
Defined.
Definition construct G P n k t j u
 (HM:derives G (preconditions P))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) : derives G (package P n k t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite preconditions_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;cbn [rename_formula] in PHF;rewrite source_rename in PHF;cbn [rename_term] in PHF.
 pose proof (ArithmeticHeadPathProgram.exists_model G (path_limit P) (out_aux P) (Succ (out_aux_bound P))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !path_limit_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_path _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHS|apply under;exact PHF|eapply and_right;apply here|].
 eapply ArithmeticStandardShiftWitnesses.path_storage;eapply and_left;apply here.
Defined.
End ArithmeticStandardShiftModels.
Print Assumptions ArithmeticStandardShiftModels.ready.
Print Assumptions ArithmeticStandardShiftModels.construct.

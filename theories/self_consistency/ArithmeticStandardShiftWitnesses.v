(** Construct both endpoint insertions after the two actual target tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram ArithmeticStandardProgram
 ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax ArithmeticStandardShiftCarrier ArithmeticStandardShift ArithmeticStandardShiftModelSyntax.
Module ArithmeticStandardShiftWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticStandardShiftSetup.ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.ArithmeticStandardShiftSyntax ArithmeticStandardShiftCarrier.ArithmeticStandardShiftCarrier ArithmeticStandardShiftModelSyntax.ArithmeticStandardShiftModelSyntax.
Definition path_storage G P H (BH:derives G (Le H (ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.capacity (Succ (path_limit P))))) : derives G (Le H (storage P)).
Proof. eapply transitive;[exact BH|apply extend_right]. Defined.
Definition standard_storage G P D (BD:derives G (Le D (ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.capacity (Succ (standard_limit P))))) : derives G (Le D (storage P)).
Proof. eapply transitive;[exact BD|eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]]. Defined.
Definition shift_storage G P k t a (HI:derives G (shifted P k t a)) : derives G (Le a (storage P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (shift_table P) (Succ (shift_bound P)) Shift [k;t;a] 2 HI)|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition complete G P n k t j u H D a b (HM:derives G (conditions (instance P H D)))
 (BH:derives G (Le H (storage P))) (BD:derives G (Le D (storage P)))
 (HK:derives G (Le k n)) (HS:derives G (scope P n u)) (HF:derives G (source P n t j u))
 (HI:derives G (shifted P k t a)) (HO:derives G (shifted P k u b)) : derives G (package P n k t j u).
Proof.
 eapply introduce;[exact BH|exact BD|exact (shift_storage G P k t a HI)|exact (shift_storage G P k u b HO)|].
 apply and_intro;[exact (target_path G (instance P H D) HM)|apply and_intro;[exact (target_standard G (instance P H D) HM)|]].
 apply and_intro;[exact HI|apply and_intro;[exact HO|]].
 exact (ArithmeticStandardShift.transport G (instance P H D) n k t j u a b HM HK HS HF HI HO).
Defined.
Definition after_input G P n k t j u H D a
 (HM:derives G (conditions (instance P H D)))
 (BH:derives G (Le H (storage P)))
 (BD:derives G (Le D (storage P)))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u))
 (HI:derives G (shifted P k t a)) : derives G (package P n k t j u).
Proof.
 pose proof (new_shift G (instance P H D) n k u HM HK HS) as V.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite conditions_rename,instance_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula] in PBD;rewrite storage_rename in PBD;cbn [rename_term] in PBD.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;cbn [rename_formula] in PHF;rewrite source_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;cbn [rename_formula] in PHI;rewrite shifted_rename in PHI;cbn [rename_term] in PHI.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (complete _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PBH|apply under;exact PBD|apply under;exact PHK|apply under;exact PHS|apply under;exact PHF|apply under;exact PHI|eapply and_right;eapply and_right;apply here].
Defined.
Definition construct G P n k t j u H D
 (HM:derives G (conditions (instance P H D)))
 (BH:derives G (Le H (storage P)))
 (BD:derives G (Le D (storage P)))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n u))
 (HF:derives G (source P n t j u)) : derives G (package P n k t j u).
Proof.
 pose proof (new_shift G (instance P H D) n k t HM HK (source_scope G (instance P H D) n t j u HM HF HS)) as V.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite conditions_rename,instance_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula] in PBD;rewrite storage_rename in PBD;cbn [rename_term] in PBD.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;cbn [rename_formula] in PHF;rewrite source_rename in PHF;cbn [rename_term] in PHF.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_input _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PBH|apply under;exact PBD|apply under;exact PHK|apply under;exact PHS|apply under;exact PHF|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticStandardShiftWitnesses.
Print Assumptions ArithmeticStandardShiftWitnesses.construct.

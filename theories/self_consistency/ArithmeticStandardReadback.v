(** Bounded EA construction of standard readback from the original accepted
    standard reduction and normal target. All enlarged tables and the literal
    readback certificate are conclusions, with trace and count retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedBlockMapping
 ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits ArithmeticStandardTraceSyntax
 ArithmeticStandardTraceModelSyntax ArithmeticStandardTraceModelConstruction ArithmeticStandardTraceOutput.
Module ArithmeticStandardReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax ArithmeticStandardTraceModelSyntax.ArithmeticStandardTraceModelSyntax.
Definition matrix P n t j u R T H J K U:=And (point P R T H J K U)
 (ArithmeticStandardTraceOutput.result P J K U n t j u).
Definition package P n t j u:=exists_block 6 (storage P)
 (matrix (up_parameters 6 P) (up 6 n) (up 6 t) (up 6 j) (up 6 u)
 (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma matrix_bounded P n t j u R T H J K U : bounded (matrix P n t j u R T H J K U).
Proof. apply bounded_and;[apply point_bounded|apply ArithmeticStandardTraceOutput.result_bounded]. Qed.
Lemma package_bounded P n t j u : bounded (package P n t j u).
Proof. apply exists_bounded,matrix_bounded. Qed.
Lemma matrix_rename P n t j u R T H J K U f : rename_formula f (matrix P n t j u R T H J K U)=
 matrix (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u)
 (rename_term f R) (rename_term f T) (rename_term f H) (rename_term f J) (rename_term f K) (rename_term f U).
Proof. unfold matrix;cbn [rename_formula];rewrite point_rename,ArithmeticStandardTraceOutput.result_rename;reflexivity. Qed.
Lemma matrix_subst P n t j u R T H J K U f : subst_formula f (matrix P n t j u R T H J K U)=
 matrix (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u)
 (subst_term f R) (subst_term f T) (subst_term f H) (subst_term f J) (subst_term f K) (subst_term f U).
Proof. unfold matrix;cbn [subst_formula];rewrite point_subst,ArithmeticStandardTraceOutput.result_subst;reflexivity. Qed.
Lemma package_rename P n t j u f : rename_formula f (package P n t j u)=
 package (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold package;rewrite block_rename,matrix_rename,storage_rename,up_parameters_rename,!up_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst P n t j u f : subst_formula f (package P n t j u)=
 package (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,matrix_subst,storage_subst,up_parameters_subst,!lifted_up;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition construct G P n t j u (HO:derives G (original P))
 (HF:derives G (source P n t j u)) (HN:derives G (normal P n u)) : derives G (package P n t j u).
Proof.
 pose proof (push 6 (storage P) G _ HO) as PO;unfold ArithmeticQuantifierBlocks.raise in PO;rewrite original_rename in PO.
 pose proof (push 6 (storage P) G _ HF) as PF;unfold ArithmeticQuantifierBlocks.raise in PF;rewrite source_rename in PF.
 pose proof (push 6 (storage P) G _ HN) as PN;unfold ArithmeticQuantifierBlocks.raise in PN;rewrite normal_rename in PN.
 unfold package;eapply ArithmeticBoundedBlockMapping.map_block;[|apply ArithmeticStandardTraceModelConstruction.construct].
 apply and_intro;[apply here|].
 eapply ArithmeticStandardTraceOutput.readback;[relax PO|apply here|relax PF|relax PN].
Defined.
Definition sound G P n t j u : derives G (Imp (original P)
 (Imp (source P n t j u) (Imp (normal P n u) (package P n t j u)))).
Proof. apply imp_intro,imp_intro,imp_intro;apply construct;
 [apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticStandardReadback.
Print Assumptions ArithmeticStandardReadback.construct.
Print Assumptions ArithmeticStandardReadback.sound.

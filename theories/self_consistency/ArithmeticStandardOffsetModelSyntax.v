(** Bounded package for both target counted models, actual endpoint offsets and exact-count Standard transport. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticHeadOffsetBounds ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticFiniteSetActions ArithmeticWitnessAssignments.
Module ArithmeticStandardOffsetModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.
Definition path_limit P:=ArithmeticHeadOffsetBounds.limit (head_setup P) (old_path_bound P).
Definition standard_limit P:=ArithmeticHeadOffsetBounds.limit (head_setup P) (old_standard_bound P).
Definition storage P:=Add (capacity (Succ (path_limit P))) (Add (capacity (Succ (standard_limit P))) (offset_bound P)).
Lemma path_limit_rename P f : rename_term f (path_limit P)=path_limit (rename_parameters f P).
Proof. unfold path_limit,capacity;cbn [rename_term];rewrite ArithmeticHeadOffsetBounds.limit_rename,head_rename;reflexivity. Qed.
Lemma path_limit_subst P f : subst_term f (path_limit P)=path_limit (subst_parameters f P).
Proof. unfold path_limit,capacity;cbn [subst_term];rewrite ArithmeticHeadOffsetBounds.limit_subst,head_subst;reflexivity. Qed.
Lemma standard_limit_rename P f : rename_term f (standard_limit P)=standard_limit (rename_parameters f P).
Proof. unfold standard_limit,capacity;cbn [rename_term];rewrite ArithmeticHeadOffsetBounds.limit_rename,head_rename;reflexivity. Qed.
Lemma standard_limit_subst P f : subst_term f (standard_limit P)=standard_limit (subst_parameters f P).
Proof. unfold standard_limit,capacity;cbn [subst_term];rewrite ArithmeticHeadOffsetBounds.limit_subst,head_subst;reflexivity. Qed.
Lemma storage_rename P f : rename_term f (storage P)=storage (rename_parameters f P).
Proof. unfold storage,capacity;cbn [rename_term];rewrite path_limit_rename,standard_limit_rename;reflexivity. Qed.
Lemma storage_subst P f : subst_term f (storage P)=storage (subst_parameters f P).
Proof. unfold storage,capacity;cbn [subst_term];rewrite path_limit_subst,standard_limit_subst;reflexivity. Qed.
Definition instance P H D:=StandardOffsetParameters (head_setup P) (old_path_bound P) (old_path_table P) (old_standard_bound P) (old_standard_table P) (path_limit P) H (standard_limit P) D.
Lemma instance_rename P H D f : rename_parameters f (instance P H D)=instance (rename_parameters f P) (rename_term f H) (rename_term f D).
Proof. unfold instance,rename_parameters,map_parameters;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite path_limit_rename,standard_limit_rename;reflexivity. Qed.
Lemma instance_subst P H D f : subst_parameters f (instance P H D)=instance (subst_parameters f P) (subst_term f H) (subst_term f D).
Proof. unfold instance,subst_parameters,map_parameters;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite path_limit_subst,standard_limit_subst;reflexivity. Qed.
Definition point P n k e t j u H D a b:=And (target_path_f (instance P H D))
 (And (target_standard_f (instance P H D)) (And (shifted P k e t a) (And (shifted P k e u b) (output (instance P H D) n e a j b)))).
Definition package P n k e t j u:=exists_block 4 (storage P)
 (point (up_parameters 4 P) (up 4 n) (up 4 k) (up 4 e) (up 4 t) (up 4 j) (up 4 u) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P n k e t j u H D a b : bounded (point P n k e t j u H D a b).
Proof. apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|apply bounded_and;[apply ArithmeticStandardProgram.model_bounded|apply bounded_and;[apply shifted_bounded|apply bounded_and;[apply shifted_bounded|apply output_bounded]]]]. Qed.
Lemma package_bounded P n k e t j u : bounded (package P n k e t j u).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P n k e t j u H D a b f : rename_formula f (point P n k e t j u H D a b)=point (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f e) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f H) (rename_term f D) (rename_term f a) (rename_term f b).
Proof. unfold point,target_path_f,target_standard_f;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,!shifted_rename,output_rename,instance_rename;unfold instance;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite path_limit_rename,standard_limit_rename;reflexivity. Qed.
Lemma point_subst P n k e t j u H D a b f : subst_formula f (point P n k e t j u H D a b)=point (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f e) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f H) (subst_term f D) (subst_term f a) (subst_term f b).
Proof. unfold point,target_path_f,target_standard_f;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.model_subst,ArithmeticStandardProgram.model_subst,!shifted_subst,output_subst,instance_subst;unfold instance;cbn [head_setup old_path_bound old_path_table old_standard_bound old_standard_table new_path_bound new_path_table new_standard_bound new_standard_table];rewrite path_limit_subst,standard_limit_subst;reflexivity. Qed.
Lemma package_rename P n k e t j u f : rename_formula f (package P n k e t j u)=package (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f e) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst P n k e t j u f : subst_formula f (package P n k e t j u)=package (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f e) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G P n k e t j u H D a b
 (BH:derives G (Le H (storage P))) (BD:derives G (Le D (storage P)))
 (BA:derives G (Le a (storage P))) (BB:derives G (Le b (storage P)))
 (HP:derives G (point P n k e t j u H D a b)) : derives G (package P n k e t j u).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun z=>match z with 0=>b|1=>a|2=>D|_=>H end)).
 - intros [|[|[|[|z]]]] Hz;try lia;assumption.
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];exact HP.
Defined.

End ArithmeticStandardOffsetModelSyntax.

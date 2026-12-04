(** Five bounded auxiliary tables for raw substitution with a freely chosen final carrier. The package is independent of replacement terms and their scopes, so one construction supports every later substitution in the fixed models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionModelSyntax ArithmeticOffsetShiftProgram ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticHornModelSubstitution.
Module ArithmeticRawStaticModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionModelSyntax.ArithmeticRawSubstitutionModelSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition storage B W:=Add (capacity (Succ (offsets B))) (Add (capacity (Succ (shifts B))) (Add (capacity (Succ (scopes B))) (capacity (Succ W)))).
Definition instance B S W R T U Q D:=RawSubstitutionParameters B S (offsets B) R T (shifts B) U (scopes B) Q W D Zero Zero.
Lemma storage_rename B W f : rename_term f (storage B W)=storage (rename_term f B) (rename_term f W).
Proof. unfold storage,capacity;cbn [rename_term];rewrite offsets_rename,shifts_rename,scopes_rename;reflexivity. Qed.
Lemma storage_subst B W f : subst_term f (storage B W)=storage (subst_term f B) (subst_term f W).
Proof. unfold storage,capacity;cbn [subst_term];rewrite offsets_subst,shifts_subst,scopes_subst;reflexivity. Qed.
Lemma instance_rename B S W R T U Q D f : rename_parameters f (instance B S W R T U Q D)=instance (rename_term f B) (rename_term f S) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f Q) (rename_term f D).
Proof. unfold instance,rename_parameters,map_parameters;cbn [source_bound source_table offset_bound offset_syntax offset_table shift_bound shift_table scope_bound scope_table target_bound target_table replacement_context replacement];rewrite offsets_rename,shifts_rename,scopes_rename;reflexivity. Qed.
Lemma instance_subst B S W R T U Q D f : subst_parameters f (instance B S W R T U Q D)=instance (subst_term f B) (subst_term f S) (subst_term f W) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f Q) (subst_term f D).
Proof. unfold instance,subst_parameters,map_parameters;cbn [source_bound source_table offset_bound offset_syntax offset_table shift_bound shift_table scope_bound scope_table target_bound target_table replacement_context replacement];rewrite offsets_subst,shifts_subst,scopes_subst;reflexivity. Qed.
Definition point B W R T U Q D:=And (model (offsets B) R (Succ (offsets B)))
 (And (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B)))
 (And (model (shifts B) U (Succ (shifts B))) (And (model (scopes B) Q (Succ (scopes B))) (model W D (Succ W))))).
Definition package B W:=exists_block 5 (storage B W) (point (up 5 B) (up 5 W) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded B W R T U Q D : bounded (point B W R T U Q D).
Proof. unfold point;apply bounded_and;[apply original_bounded|apply bounded_and;[apply ArithmeticOffsetShiftProgram.model_bounded|]].
 do 2 (apply bounded_and;[apply original_bounded|]);apply original_bounded. Qed.
Lemma package_bounded B W : bounded (package B W).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B W R T U Q D f : rename_formula f (point B W R T U Q D)=point (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f Q) (rename_term f D).
Proof. unfold point;cbn [rename_formula];rewrite !model_rename,ArithmeticOffsetShiftProgram.model_rename,!offsets_rename,shifts_rename,scopes_rename;reflexivity. Qed.
Lemma point_subst B W R T U Q D f : subst_formula f (point B W R T U Q D)=point (subst_term f B) (subst_term f W) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f Q) (subst_term f D).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticOffsetShiftProgram.model_subst,!offsets_subst,shifts_subst,scopes_subst;reflexivity. Qed.
Lemma package_rename B W f : rename_formula f (package B W)=package (rename_term f B) (rename_term f W).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst B W f : subst_formula f (package B W)=package (subst_term f B) (subst_term f W).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B W R T U Q D
 (BR:derives G (Le R (capacity (Succ (offsets B))))) (BT:derives G (Le T (capacity (Succ (offsets B)))))
 (BU:derives G (Le U (capacity (Succ (shifts B))))) (BQ:derives G (Le Q (capacity (Succ (scopes B))))) (BD:derives G (Le D (capacity (Succ W))))
 (HP:derives G (point B W R T U Q D)) : derives G (package B W).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun z=>match z with 0=>D|1=>Q|2=>U|3=>T|_=>R end)).
 - intros [|[|[|[|[|z]]]]] Hz;try lia;unfold storage.
   + eapply transitive;[exact BD|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BQ|]. eapply transitive;[apply extend_right|]. do 2 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BU|]. eapply transitive;[apply extend_right|apply extend_left].
   + eapply transitive;[exact BT|apply extend_right].
   + eapply transitive;[exact BR|apply extend_right].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP. Defined.

End ArithmeticRawStaticModelSyntax.

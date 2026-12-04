(** Bounded package of all five constructed finite tables and a literal raw-substitution witness. All carriers are fixed elementary expressions in the source carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticScopeCarrier ArithmeticSerializationBounds ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticLeastModelSubstitution ArithmeticBoundedHornOperator ArithmeticHornModelSubstitution.
Module ArithmeticRawSubstitutionModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition offsets B:=ArithmeticOffsetShiftEnvelopes.limit B.
Definition shifts B:=ArithmeticInterchangeCarrier.limit (offsets B).
Definition scopes B:=Add (shifts B) (ArithmeticScopeCarrier.scope_limit (offsets B)).
Definition target B:=Add (ArithmeticSerializationBounds.limit (scopes B)) (ArithmeticRawSubstitutionBounds.limit B (offsets B)).
Definition storage B:=Add (capacity (Succ (offsets B))) (Add (capacity (Succ (shifts B))) (Add (capacity (Succ (scopes B))) (capacity (Succ (target B))))).
Lemma offsets_rename B f : rename_term f (offsets B)=offsets (rename_term f B).
Proof. unfold offsets;cbn [rename_term];rewrite !ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma offsets_subst B f : subst_term f (offsets B)=offsets (subst_term f B).
Proof. unfold offsets;cbn [subst_term];rewrite !ArithmeticOffsetShiftEnvelopes.limit_subst;reflexivity. Qed.
Lemma shifts_rename B f : rename_term f (shifts B)=shifts (rename_term f B).
Proof. unfold shifts;cbn [rename_term];rewrite !ArithmeticInterchangeCarrier.limit_rename,!offsets_rename;reflexivity. Qed.
Lemma shifts_subst B f : subst_term f (shifts B)=shifts (subst_term f B).
Proof. unfold shifts;cbn [subst_term];unfold ArithmeticInterchangeCarrier.limit;rewrite invoke_subst;cbn [map];rewrite !offsets_subst;reflexivity. Qed.
Lemma scopes_rename B f : rename_term f (scopes B)=scopes (rename_term f B).
Proof. unfold scopes;cbn [rename_term];rewrite !shifts_rename,!ArithmeticScopeCarrier.scope_limit_rename,!offsets_rename;reflexivity. Qed.
Lemma scopes_subst B f : subst_term f (scopes B)=scopes (subst_term f B).
Proof. unfold scopes;cbn [subst_term];rewrite !shifts_subst,!ArithmeticScopeCarrier.scope_limit_subst,!offsets_subst;reflexivity. Qed.
Lemma target_rename B f : rename_term f (target B)=target (rename_term f B).
Proof. unfold target;cbn [rename_term];rewrite !ArithmeticSerializationBounds.limit_rename,!scopes_rename,!ArithmeticRawSubstitutionBounds.limit_rename,!offsets_rename;reflexivity. Qed.
Lemma target_subst B f : subst_term f (target B)=target (subst_term f B).
Proof. unfold target;cbn [subst_term];rewrite !ArithmeticSerializationBounds.limit_subst,!scopes_subst,!ArithmeticRawSubstitutionBounds.limit_subst,!offsets_subst;reflexivity. Qed.
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,capacity;cbn [rename_term];rewrite !offsets_rename,!shifts_rename,!scopes_rename,!target_rename;reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,capacity;cbn [subst_term];rewrite !offsets_subst,!shifts_subst,!scopes_subst,!target_subst;reflexivity. Qed.
Definition instance B S n v R T U Q D:=RawSubstitutionParameters B S (offsets B) R T (shifts B) U (scopes B) Q (target B) D n v.
Lemma instance_rename B S n v R T U Q D f : rename_parameters f (instance B S n v R T U Q D)=instance (rename_term f B) (rename_term f S) (rename_term f n) (rename_term f v) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f Q) (rename_term f D).
Proof. unfold instance,rename_parameters,map_parameters;cbn [source_bound source_table offset_bound offset_syntax offset_table shift_bound shift_table scope_bound scope_table target_bound target_table replacement_context replacement];rewrite offsets_rename,shifts_rename,scopes_rename,target_rename;reflexivity. Qed.
Lemma instance_subst B S n v R T U Q D f : subst_parameters f (instance B S n v R T U Q D)=instance (subst_term f B) (subst_term f S) (subst_term f n) (subst_term f v) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f Q) (subst_term f D).
Proof. unfold instance,subst_parameters,map_parameters;cbn [source_bound source_table offset_bound offset_syntax offset_table shift_bound shift_table scope_bound scope_table target_bound target_table replacement_context replacement];rewrite offsets_subst,shifts_subst,scopes_subst,target_subst;reflexivity. Qed.
Definition point B S n v k t R T U Q D:=And (model (offsets B) R (Succ (offsets B))) (And (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B))) (And (model (shifts B) U (Succ (shifts B))) (And (model (scopes B) Q (Succ (scopes B))) (And (model (target B) D (Succ (target B))) (certificate (instance B S n v R T U Q D) n k v t))))).
Definition package B S n v k t:=exists_block 5 (storage B) (point (up 5 B) (up 5 S) (up 5 n) (up 5 v) (up 5 k) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma original_bounded B R : bounded (model B R (Succ B)).
Proof. apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticBoundedHornOperator.operator_bounded. Qed.
Lemma point_bounded B S n v k t R T U Q D : bounded (point B S n v k t R T U Q D).
Proof. unfold point;apply bounded_and;[apply original_bounded|apply bounded_and;[apply ArithmeticOffsetShiftProgram.model_bounded|]].
 do 3 (apply bounded_and;[apply original_bounded|]);apply certificate_bounded. Qed.
Lemma package_bounded B S n v k t : bounded (package B S n v k t).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B S n v k t R T U Q D f : rename_formula f (point B S n v k t R T U Q D)=point (rename_term f B) (rename_term f S) (rename_term f n) (rename_term f v) (rename_term f k) (rename_term f t) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f Q) (rename_term f D).
Proof. unfold point;cbn [rename_formula];rewrite !model_rename,ArithmeticOffsetShiftProgram.model_rename,certificate_rename,instance_rename,!offsets_rename,shifts_rename,scopes_rename,target_rename;reflexivity. Qed.
Lemma package_rename B S n v k t f : rename_formula f (package B S n v k t)=package (rename_term f B) (rename_term f S) (rename_term f n) (rename_term f v) (rename_term f k) (rename_term f t).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B S n v k t R T U Q D f : subst_formula f (point B S n v k t R T U Q D)=point (subst_term f B) (subst_term f S) (subst_term f n) (subst_term f v) (subst_term f k) (subst_term f t) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f Q) (subst_term f D).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticOffsetShiftProgram.model_subst,certificate_subst,instance_subst,!offsets_subst,shifts_subst,scopes_subst,target_subst;reflexivity. Qed.
Lemma package_subst B S n v k t f : subst_formula f (package B S n v k t)=package (subst_term f B) (subst_term f S) (subst_term f n) (subst_term f v) (subst_term f k) (subst_term f t).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B S n v k t R T U Q D
 (BR:derives G (Le R (capacity (Succ (offsets B))))) (BT:derives G (Le T (capacity (Succ (offsets B)))))
 (BU:derives G (Le U (capacity (Succ (shifts B))))) (BQ:derives G (Le Q (capacity (Succ (scopes B))))) (BD:derives G (Le D (capacity (Succ (target B)))))
 (HP:derives G (point B S n v k t R T U Q D)) : derives G (package B S n v k t).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun z=>match z with 0=>D|1=>Q|2=>U|3=>T|_=>R end)).
 - intros [|[|[|[|[|z]]]]] Hz;try lia;unfold storage.
   + eapply transitive;[exact BD|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BQ|]. eapply transitive;[apply extend_right|]. do 2 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BU|]. eapply transitive;[apply extend_right|apply extend_left].
   + eapply transitive;[exact BT|apply extend_right].
   + eapply transitive;[exact BR|apply extend_right].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP. Defined.

End ArithmeticRawSubstitutionModelSyntax.

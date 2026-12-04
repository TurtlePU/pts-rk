(** Construct seven additional finite models for head application and common beta output, reusing all forty counted-substitution auxiliaries. The dependent sequence has unconditional bounded EA existence and an exact certificate bridge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticModelTelescope ArithmeticCountedModelSyntax ArithmeticStandardExtensionBounds.
Module ArithmeticStandardExtensionModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds.
Definition request_at B (f g:nat->term) i:=match i with 0=>Head B (f 23) (raw B)|1=>Normalized (application_limit B) (f 0) (raw B)|2=>Head (application_limit B) (g 1) (application_limit B)|3=>Original (final_common B)|4=>Normalized (final_normal B) (g 3) (final_common B)|5=>Head (final_path B) (g 4) (final_normal B)|6=>Standard (final_standard B) (g 5) (final_path B)|_=>Original Zero end.
Lemma request_rename B f g i r : map_request (rename_term r) (request_at B f g i)=request_at (rename_term r B) (fun k=>rename_term r (f k)) (fun k=>rename_term r (g k)) i.
Proof. do 7 (destruct i as [|i];[cbn [request_at map_request];rewrite ?raw_rename,?application_limit_rename,?final_common_rename,?final_normal_rename,?final_path_rename,?final_standard_rename;reflexivity|]);reflexivity. Qed.
Lemma request_subst B f g i r : map_request (subst_term r) (request_at B f g i)=request_at (subst_term r B) (fun k=>subst_term r (f k)) (fun k=>subst_term r (g k)) i.
Proof. do 7 (destruct i as [|i];[cbn [request_at map_request];rewrite ?raw_subst,?application_limit_subst,?final_common_subst,?final_normal_subst,?final_path_subst,?final_standard_subst;reflexivity|]);reflexivity. Qed.

Definition row B f g i:=And (Le (g i) (storage (request_at B f g i))) (certificate (request_at B f g i) (g i)).
Lemma row_bounded B f g i : bounded (row B f g i).
Proof. apply bounded_and;[constructor|apply certificate_bounded]. Qed.
Lemma row_rename B f g i r : rename_formula r (row B f g i)=row (rename_term r B) (fun k=>rename_term r (f k)) (fun k=>rename_term r (g k)) i.
Proof. unfold row;cbn [rename_formula];rewrite storage_rename,certificate_rename,!request_rename;reflexivity. Qed.
Lemma row_subst B f g i r : subst_formula r (row B f g i)=row (subst_term r B) (fun k=>subst_term r (f k)) (fun k=>subst_term r (g k)) i.
Proof. unfold row;cbn [subst_formula];rewrite storage_subst,certificate_subst,!request_subst;reflexivity. Qed.
Definition point B f g:=ArithmeticCountedModelSyntax.conjunction (map (row B f g) (seq 0 7)).
Lemma point_bounded B f g : bounded (point B f g).
Proof. apply ArithmeticCountedModelSyntax.conjunction_bounded;intros A H;apply in_map_iff in H as [i [<- H]];apply row_bounded. Qed.
Lemma point_rename B f g r : rename_formula r (point B f g)=point (rename_term r B) (fun k=>rename_term r (f k)) (fun k=>rename_term r (g k)).
Proof. unfold point;rewrite ArithmeticCountedModelSyntax.conjunction_rename,map_map;f_equal;apply map_ext;intro i;apply row_rename. Qed.
Lemma point_subst B f g r : subst_formula r (point B f g)=point (subst_term r B) (fun k=>subst_term r (f k)) (fun k=>subst_term r (g k)).
Proof. unfold point;rewrite ArithmeticCountedModelSyntax.conjunction_subst,map_map;f_equal;apply map_ext;intro i;apply row_subst. Qed.
Definition get G B f g i (HI:i<7) (HP:derives G (point B f g)) : derives G (row B f g i).
Proof. eapply (ArithmeticCountedModelSyntax.conjunction_get _ G _ i);[|exact HP].
 rewrite nth_error_map,nth_error_seq;assert (E:Nat.ltb i 7=true) by (apply Nat.ltb_lt;exact HI);rewrite E;reflexivity. Defined.
Definition model_at G B f g i (HI:i<7) (HP:derives G (point B f g)) : derives G (certificate (request_at B f g i) (g i)).
Proof. eapply and_right;exact (get G B f g i HI HP). Defined.
Definition bound_at G B f g i (HI:i<7) (HP:derives G (point B f g)) : derives G (Le (g i) (storage (request_at B f g i))).
Proof. eapply and_left;exact (get G B f g i HI HP). Defined.
Definition requests B f:=map (fun i=>request_at (up i B) (fun k=>up i (f k)) (fun k=>Var (i-S k)) i) (seq 0 7).
Lemma requests_length B f : length (requests B f)=7.
Proof. reflexivity. Qed.
Definition package B f:=telescope (requests B f).
Definition construct G B f : derives G (package B f).
Proof. apply ArithmeticModelTelescope.construct. Defined.
Lemma package_bounded B f : bounded (package B f).
Proof. apply telescope_bounded. Qed.
Lemma certificate_exact B f : certificates (requests B f)=point (up 7 B) (fun k=>up 7 (f k)) (fun i=>Var (6-i)).
Proof.
 unfold requests,point;cbn [seq map certificates length ArithmeticCountedModelSyntax.conjunction].
 unfold raise,shift_term;cbn [rename_formula rename_term];rewrite !storage_rename,!certificate_rename,!request_rename.
 cbn [rename_term];unfold row.
 do 7 (apply f_equal2;[cbn [request_at map_request];repeat progress (cbn [rename_term];rewrite ?raw_rename,?application_limit_rename,?final_common_rename,?final_normal_rename,?final_path_rename,?final_standard_rename);unfold up;rewrite !rename_term_comp;reflexivity|]);reflexivity.
Qed.
Definition certify G B f : derives (context (requests B f) G) (point (up 7 B) (fun k=>up 7 (f k)) (fun i=>Var (6-i))).
Proof. rewrite <-certificate_exact;apply ArithmeticModelTelescope.certify. Defined.
Definition use_point G B f A
 (H:derives (point (up 7 B) (fun k=>up 7 (f k)) (fun i=>Var (6-i))::context (requests B f) G) (raise 7 A)) : derives G A.
Proof. apply (use_certificates G (requests B f) A);rewrite requests_length,certificate_exact;exact H. Defined.

End ArithmeticStandardExtensionModels.

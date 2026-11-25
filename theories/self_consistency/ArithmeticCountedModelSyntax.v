(** Forty dependent existing least-model requests for the shared counted-substitution setup. The ordered schema retains every actual certificate and storage bound; its bounded existence is an unconditional EA deduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticModelTelescope ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionInterchangeModelBounds.
Module ArithmeticCountedModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticModelTelescope.ArithmeticModelTelescope.
Definition request_at B (f:nat->term) i:=match i with
| 0=>Original (raw B)
| 1=>Original (offsets B)
| 2=>Offset (offsets B) (f 1)
| 3=>Original (ArithmeticRawSubstitutionModelSyntax.shifts (raw B))
| 4=>Original (ArithmeticRawSubstitutionModelSyntax.scopes (raw B))
| 5=>Original (sub B)
| 6=>Normalized (sub B) (f 5) (sub B)
| 7=>Original (ArithmeticSubstitutionInterchangeModelBounds.inputs (sub B))
| 8=>Original (ArithmeticRawSubstitutionModelSyntax.offsets (ArithmeticSubstitutionInterchangeModelBounds.inputs (sub B)))
| 9=>Offset (ArithmeticRawSubstitutionModelSyntax.offsets (ArithmeticSubstitutionInterchangeModelBounds.inputs (sub B))) (f 8)
| 10=>Original (ArithmeticRawSubstitutionModelSyntax.shifts (ArithmeticSubstitutionInterchangeModelBounds.inputs (sub B)))
| 11=>Original (ArithmeticRawSubstitutionModelSyntax.scopes (ArithmeticSubstitutionInterchangeModelBounds.inputs (sub B)))
| 12=>Original (ArithmeticSubstitutionInterchangeModelBounds.compact (sub B))
| 13=>Original (ArithmeticSubstitutionInterchangeModelBounds.lift_scopes (sub B))
| 14=>Original (ArithmeticRawSubstitutionModelSyntax.offsets (ArithmeticSubstitutionInterchangeModelBounds.lift_scopes (sub B)))
| 15=>Offset (ArithmeticRawSubstitutionModelSyntax.offsets (ArithmeticSubstitutionInterchangeModelBounds.lift_scopes (sub B))) (f 14)
| 16=>Original (ArithmeticRawSubstitutionModelSyntax.shifts (ArithmeticSubstitutionInterchangeModelBounds.lift_scopes (sub B)))
| 17=>Original (ArithmeticRawSubstitutionModelSyntax.scopes (ArithmeticSubstitutionInterchangeModelBounds.lift_scopes (sub B)))
| 18=>Original (head_original B)
| 19=>Original (ArithmeticSubstitutionInterchangeModelBounds.lifts (sub B))
| 20=>Normalized (head_aux B) (f 18) (head_original B)
| 21=>Head (head_path B) (f 20) (head_aux B)
| 22=>Nodes (nodes B)
| 23=>Normalized (raw B) (f 0) (raw B)
| 24=>Original (completion B)
| 25=>Original (ArithmeticRawSubstitutionModelSyntax.offsets (completion B))
| 26=>Offset (ArithmeticRawSubstitutionModelSyntax.offsets (completion B)) (f 25)
| 27=>Original (ArithmeticRawSubstitutionModelSyntax.shifts (completion B))
| 28=>Original (ArithmeticRawSubstitutionModelSyntax.scopes (completion B))
| 29=>Original (compact B)
| 30=>Original (offset_scopes B)
| 31=>Original (offset_shifts B)
| 32=>Original (offset_original B)
| 33=>Normalized (offset_aux B) (f 32) (offset_original B)
| 34=>Head (offset_path B) (f 33) (offset_aux B)
| 35=>Standard (offset_path B) (f 34) (offset_path B)
| 36=>Original (common B)
| 37=>Normalized (normal B) (f 36) (common B)
| 38=>Head (path B) (f 37) (normal B)
| 39=>Standard (standard B) (f 38) (path B)
| _=>Original Zero end.
Lemma request_rename B f i g : map_request (rename_term g) (request_at B f i)=request_at (rename_term g B) (fun k=>rename_term g (f k)) i.
Proof.
 do 40 (destruct i as [|i];[cbn [request_at map_request];repeat progress (cbn [rename_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.offsets_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename,?ArithmeticSubstitutionInterchangeModelBounds.inputs_rename,?ArithmeticSubstitutionInterchangeModelBounds.compact_rename,?ArithmeticSubstitutionInterchangeModelBounds.lift_scopes_rename,?ArithmeticSubstitutionInterchangeModelBounds.lifts_rename,?raw_rename,?offsets_rename,?sub_rename,?head_original_rename,?head_aux_rename,?head_path_rename,?nodes_rename,?completion_rename,?compact_rename,?offset_scopes_rename,?offset_shifts_rename,?offset_original_rename,?offset_aux_rename,?offset_path_rename,?common_rename,?fields_rename,?normal_rename,?path_rename,?standard_rename);reflexivity|]);reflexivity. Qed.
Lemma request_subst B f i g : map_request (subst_term g) (request_at B f i)=request_at (subst_term g B) (fun k=>subst_term g (f k)) i.
Proof.
 do 40 (destruct i as [|i];[cbn [request_at map_request];repeat progress (cbn [subst_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.offsets_subst,?ArithmeticRawSubstitutionModelSyntax.shifts_subst,?ArithmeticRawSubstitutionModelSyntax.scopes_subst,?ArithmeticSubstitutionInterchangeModelBounds.inputs_subst,?ArithmeticSubstitutionInterchangeModelBounds.compact_subst,?ArithmeticSubstitutionInterchangeModelBounds.lift_scopes_subst,?ArithmeticSubstitutionInterchangeModelBounds.lifts_subst,?raw_subst,?offsets_subst,?sub_subst,?head_original_subst,?head_aux_subst,?head_path_subst,?nodes_subst,?completion_subst,?compact_subst,?offset_scopes_subst,?offset_shifts_subst,?offset_original_subst,?offset_aux_subst,?offset_path_subst,?common_subst,?fields_subst,?normal_subst,?path_subst,?standard_subst);reflexivity|]);reflexivity. Qed.

Lemma request_ext B f g i (H:forall k,f k=g k) : request_at B f i=request_at B g i.
Proof. do 40 (destruct i as [|i];[cbn [request_at];repeat rewrite H;reflexivity|]);reflexivity. Qed.
Definition row B f i:=And (Le (f i) (storage (request_at B f i))) (certificate (request_at B f i) (f i)).
Lemma row_bounded B f i : bounded (row B f i).
Proof. apply bounded_and;[constructor|apply certificate_bounded]. Qed.
Lemma row_rename B f i g : rename_formula g (row B f i)=row (rename_term g B) (fun k=>rename_term g (f k)) i.
Proof. unfold row;cbn [rename_formula];rewrite storage_rename,certificate_rename,!request_rename;reflexivity. Qed.
Lemma row_subst B f i g : subst_formula g (row B f i)=row (subst_term g B) (fun k=>subst_term g (f k)) i.
Proof. unfold row;cbn [subst_formula];rewrite storage_subst,certificate_subst,!request_subst;reflexivity. Qed.
Lemma row_ext B f g i (H:forall k,f k=g k) : row B f i=row B g i.
Proof. unfold row;rewrite (request_ext B f g i H),H;reflexivity. Qed.
Fixpoint conjunction xs:=match xs with []=>Eq Zero Zero|A::xs=>And A (conjunction xs) end.
Lemma conjunction_bounded xs : (forall A,In A xs->bounded A)->bounded (conjunction xs).
Proof. induction xs;intro H;cbn [conjunction];[constructor|apply bounded_and;[apply H;left;reflexivity|apply IHxs;intros A HA;apply H;right;exact HA]]. Qed.
Lemma conjunction_rename xs g : rename_formula g (conjunction xs)=conjunction (map (rename_formula g) xs).
Proof. induction xs;cbn [conjunction map rename_formula rename_term];congruence. Qed.
Lemma conjunction_subst xs g : subst_formula g (conjunction xs)=conjunction (map (subst_formula g) xs).
Proof. induction xs;cbn [conjunction map subst_formula subst_term];congruence. Qed.
Definition conjunction_get xs : forall G A i,nth_error xs i=Some A->derives G (conjunction xs)->derives G A.
Proof. induction xs;intros G A [|i] E H;cbn [nth_error] in E;try discriminate.
 - injection E as E;subst A;eapply and_left;exact H.
 - eapply IHxs;[exact E|eapply and_right;exact H].
Defined.
Definition point B f:=conjunction (map (row B f) (seq 0 40)).
Lemma point_bounded B f : bounded (point B f).
Proof. apply conjunction_bounded;intros A H;apply in_map_iff in H as [i [<- H]];apply row_bounded. Qed.
Lemma point_rename B f g : rename_formula g (point B f)=point (rename_term g B) (fun k=>rename_term g (f k)).
Proof. unfold point;rewrite conjunction_rename,map_map;f_equal;apply map_ext;intro i;apply row_rename. Qed.
Lemma point_subst B f g : subst_formula g (point B f)=point (subst_term g B) (fun k=>subst_term g (f k)).
Proof. unfold point;rewrite conjunction_subst,map_map;f_equal;apply map_ext;intro i;apply row_subst. Qed.
Lemma point_ext B f g (H:forall k,f k=g k) : point B f=point B g.
Proof. unfold point;f_equal;apply map_ext;intro i;apply row_ext;exact H. Qed.
Definition get G B f i (HI:i<40) (HP:derives G (point B f)) : derives G (row B f i).
Proof.
 eapply (conjunction_get _ G _ i);[|exact HP].
 rewrite nth_error_map,nth_error_seq. assert (E:Nat.ltb i 40=true) by (apply Nat.ltb_lt;exact HI). rewrite E;reflexivity.
Defined.
Definition model_at G B f i (HI:i<40) (HP:derives G (point B f)) : derives G (certificate (request_at B f i) (f i)).
Proof. eapply and_right;exact (get G B f i HI HP). Defined.
Definition bound_at G B f i (HI:i<40) (HP:derives G (point B f)) : derives G (Le (f i) (storage (request_at B f i))).
Proof. eapply and_left;exact (get G B f i HI HP). Defined.
Definition requests B:=map (fun i=>request_at (up i B) (fun k=>Var (i-S k)) i) (seq 0 40).
Lemma requests_length B : length (requests B)=40.
Proof. reflexivity. Qed.
Definition package B:=telescope (requests B).
Definition construct G B : derives G (package B).
Proof. apply ArithmeticModelTelescope.construct. Defined.
Lemma package_bounded B : bounded (package B).
Proof. apply telescope_bounded. Qed.

End ArithmeticCountedModelSyntax.

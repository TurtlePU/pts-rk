(** The mapped and aligned raw renaming invariant shares the existing proved environment formulas. One additional actual raw table is kept separate from the old hereditary table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementRenamingMode StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.
Module ArithmeticRawReplacementRenamingSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode.
Section Cutoff.
Variable same : bool.
Local Abbreviation environment := (ArithmeticRawReplacementRenamingMode.environment same).
Local Abbreviation input := (ArithmeticRawReplacementRenamingMode.input same).
Local Abbreviation environment_rename := (ArithmeticRawReplacementRenamingMode.environment_rename same).
Local Abbreviation environment_subst := (ArithmeticRawReplacementRenamingMode.environment_subst same).
Local Abbreviation input_rename := (ArithmeticRawReplacementRenamingMode.input_rename same).
Local Abbreviation input_subst := (ArithmeticRawReplacementRenamingMode.input_subst same).

Definition model P T:=ArithmeticRawReplacementProgram.model (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) T (Succ (worker_bound P)).
Definition raw P T op xs:=ArithmeticRawReplacementProgram.fact T (Succ (worker_bound P)) op xs.
Definition replaced P T n E t v:=raw P T ArithmeticRawReplacementProgram.Replace [n;E;t;v].
Lemma model_rename P T f : rename_formula f (model P T)=model (rename_parameters f P) (rename_term f T).
Proof. unfold model;rewrite ArithmeticRawReplacementProgram.model_rename;reflexivity. Qed.
Lemma model_subst P T f : subst_formula f (model P T)=model (subst_parameters f P) (subst_term f T).
Proof. unfold model;rewrite ArithmeticRawReplacementProgram.model_subst;reflexivity. Qed.
Lemma raw_rename P T op xs f : rename_formula f (raw P T op xs)=raw (rename_parameters f P) (rename_term f T) op (map (rename_term f) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma raw_subst P T op xs f : subst_formula f (raw P T op xs)=raw (subst_parameters f P) (subst_term f T) op (map (subst_term f) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Lemma raw_bounded P T op xs : bounded (raw P T op xs).
Proof. apply ArithmeticRawReplacementProgram.fact_bounded. Qed.
Lemma replaced_rename P T n E t v f : rename_formula f (replaced P T n E t v)=replaced (rename_parameters f P) (rename_term f T) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f v).
Proof. unfold replaced;rewrite raw_rename;reflexivity. Qed.
Lemma replaced_subst P T n E t v f : subst_formula f (replaced P T n E t v)=replaced (subst_parameters f P) (subst_term f T) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f v).
Proof. unfold replaced;rewrite raw_subst;reflexivity. Qed.
Lemma replaced_bounded P T n E t v : bounded (replaced P T n E t v).
Proof. apply raw_bounded. Qed.
Definition raw_field G P T op xs i (H:derives G (raw P T op xs)) : derives G (Le (nth i xs Zero) (worker_bound P)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ (worker_bound P)) (ArithmeticRawReplacementProgram.slot op) xs i H). Defined.
Lemma environment_bounded mode P k E F : bounded (environment mode P k E F).
Proof. destruct mode;[apply aligned_bounded|apply mapped_bounded]. Qed.
Lemma input_bounded mode P k t s : bounded (input mode P k t s).
Proof. destruct mode;[apply shifted_bounded|constructor]. Qed.
Definition point mode P T t n E v k F s w:=Imp (Le k n) (Imp (replaced P T n E t v)
 (Imp (environment mode P k E F) (Imp (input mode P k t s) (Imp (replaced P T (Succ n) F s w) (shifted P k v w))))).
Definition one_at mode P T t:=alls 7 (worker_bound P)
 (point mode (up_parameters 7 P) (up 7 T) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition at_code P T t:=And (one_at false P T t) (one_at true P T t).
Definition property P T:=at_code (rename_parameters Datatypes.S P) (shift_term T) (Var 0).
Lemma point_bounded mode P T t n E v k F s w : bounded (point mode P T t n E v k F s w).
Proof. unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply replaced_bounded|apply bounded_imp;[apply environment_bounded|apply bounded_imp;[apply input_bounded|apply bounded_imp;[apply replaced_bounded|apply shifted_bounded]]]]]. Qed.
Lemma point_rename mode P T t n E v k F s w f : rename_formula f (point mode P T t n E v k F s w)=point mode (rename_parameters f P) (rename_term f T) (rename_term f t) (rename_term f n) (rename_term f E) (rename_term f v) (rename_term f k) (rename_term f F) (rename_term f s) (rename_term f w).
Proof. unfold point;cbn [rename_formula];rewrite !replaced_rename,environment_rename,input_rename,shifted_rename;reflexivity. Qed.
Lemma point_subst mode P T t n E v k F s w f : subst_formula f (point mode P T t n E v k F s w)=point mode (subst_parameters f P) (subst_term f T) (subst_term f t) (subst_term f n) (subst_term f E) (subst_term f v) (subst_term f k) (subst_term f F) (subst_term f s) (subst_term f w).
Proof. unfold point;cbn [subst_formula];rewrite !replaced_subst,environment_subst,input_subst,shifted_subst;reflexivity. Qed.
Lemma one_bounded mode P T t : bounded (one_at mode P T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma one_rename mode P T t f : rename_formula f (one_at mode P T t)=one_at mode (rename_parameters f P) (rename_term f T) (rename_term f t).
Proof. unfold one_at;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma one_subst mode P T t f : subst_formula f (one_at mode P T t)=one_at mode (subst_parameters f P) (subst_term f T) (subst_term f t).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_bounded P T t : bounded (at_code P T t).
Proof. apply bounded_and;apply one_bounded. Qed.
Lemma at_rename P T t f : rename_formula f (at_code P T t)=at_code (rename_parameters f P) (rename_term f T) (rename_term f t).
Proof. unfold at_code;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma at_subst P T t f : subst_formula f (at_code P T t)=at_code (subst_parameters f P) (subst_term f T) (subst_term f t).
Proof. unfold at_code;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst P T t : inst t (property P T)=at_code P T t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P T f : rename_formula (lift_rename f) (property P T)=property (rename_parameters f P) (rename_term f T).
Proof. unfold property;rewrite at_rename,parameters_shift,rename_shift;reflexivity. Qed.
Lemma past_property P T : past (property P T)=before (property (rename_parameters Datatypes.S P) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition one_use G mode P T t n E v k F s w
 (HP:derives G (one_at mode P T t)) (HK:derives G (Le k n))
 (HF:derives G (replaced P T n E t v))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) : derives G (shifted P k v w).
Proof.
 pose (a:=fun z=>match z with 0=>w|1=>s|2=>F|3=>k|4=>v|5=>E|_=>n end).
 assert (BA:forall z,z<7->derives G (Le (a z) (worker_bound P))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold a.
 - exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;F;s;w] 3 HT).
 - exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;F;s;w] 2 HT).
 - exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [Succ n;F;s;w] 1 HT).
 - eapply transitive;[exact HK|exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [n;E;t;v] 0 HF)].
 - exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [n;E;t;v] 3 HF).
 - exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [n;E;t;v] 1 HF).
 - exact (raw_field G P T ArithmeticRawReplacementProgram.Replace [n;E;t;v] 0 HF). }
 pose proof (assigned 7 G (worker_bound P) _ a BA HP) as D.
 rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HK) HF) HE) HI) HT).
Defined.
Definition use_at G mode P T t n E v k F s w
 (HP:derives G (at_code P T t)) (HK:derives G (Le k n))
 (HF:derives G (replaced P T n E t v))
 (HE:derives G (environment mode P k E F)) (HI:derives G (input mode P k t s))
 (HT:derives G (replaced P T (Succ n) F s w)) : derives G (shifted P k v w).
Proof. eapply one_use;[|exact HK|exact HF|exact HE|exact HI|exact HT].
 destruct mode;[eapply and_right|eapply and_left];exact HP. Defined.
Definition prior_value G P T t a (HP:derives G (before (property P T) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P T a).
Proof. pose proof (use_row G _ t a HP HA) as D;rewrite property_inst in D;exact D. Defined.

End Cutoff.
End ArithmeticRawReplacementRenamingSyntax.

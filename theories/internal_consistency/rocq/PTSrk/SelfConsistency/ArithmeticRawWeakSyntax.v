(** Bounded source-code invariant for raw simultaneous replacement of weak steps. All quantified inputs are bounded by actual source/raw facts; the invariant contains no unbounded model law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementProgram ArithmeticNormalizedProgram.
Module ArithmeticRawWeakSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup.
Definition source P k t d s:=fact (input_aux P) (Succ (input_bound P)) (slot WeakTarget) [k;t;d;s].
Lemma source_rename P k t d s f : rename_formula f (source P k t d s)=source (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f s).
Proof. unfold source;rewrite fact_rename;cbn [map rename_term];reflexivity. Qed.
Lemma source_subst P k t d s f : subst_formula f (source P k t d s)=source (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f d) (subst_term f s).
Proof. unfold source;rewrite fact_subst;cbn [map subst_term];reflexivity. Qed.
Definition scoped P k t:=fact (input_table P) (Succ (input_bound P)) Scope [k;t].
Lemma scoped_rename P k t f : rename_formula f (scoped P k t)=scoped (rename_parameters f P) (rename_term f k) (rename_term f t).
Proof. unfold scoped;rewrite fact_rename;cbn [map rename_term];reflexivity. Qed.
Lemma scoped_subst P k t f : subst_formula f (scoped P k t)=scoped (subst_parameters f P) (subst_term f k) (subst_term f t).
Proof. unfold scoped;rewrite fact_subst;cbn [map subst_term];reflexivity. Qed.
Definition original P op xs:=fact (input_table P) (Succ (input_bound P)) op xs.
Lemma original_rename P op xs f : rename_formula f (original P op xs)=original (rename_parameters f P) op (map (rename_term f) xs).
Proof. unfold original;rewrite fact_rename;cbn [map rename_term];reflexivity. Qed.
Lemma original_subst P op xs f : subst_formula f (original P op xs)=original (subst_parameters f P) op (map (subst_term f) xs).
Proof. unfold original;rewrite fact_subst;cbn [map subst_term];reflexivity. Qed.
Definition target P op xs:=fact (completion_table P) (Succ (completion_bound P)) op xs.
Lemma target_rename P op xs f : rename_formula f (target P op xs)=target (rename_parameters f P) op (map (rename_term f) xs).
Proof. unfold target;rewrite fact_rename;cbn [map rename_term];rewrite completion_bound_rename;reflexivity. Qed.
Lemma target_subst P op xs f : subst_formula f (target P op xs)=target (subst_parameters f P) op (map (subst_term f) xs).
Proof. unfold target;rewrite fact_subst;cbn [map subst_term];rewrite completion_bound_subst;reflexivity. Qed.
Definition raw P op xs:=ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) op xs.
Lemma raw_rename P op xs f : rename_formula f (raw P op xs)=raw (rename_parameters f P) op (map (rename_term f) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma raw_subst P op xs f : subst_formula f (raw P op xs)=raw (subst_parameters f P) op (map (subst_term f) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_subst;cbn [map subst_term];rewrite bound_subst;reflexivity. Qed.
Definition base_scoped P n k E:=ArithmeticRawReplacementTotalSyntax.base_scoped (total P) n k E.
Lemma base_scoped_rename P n k E f : rename_formula f (base_scoped P n k E)=base_scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold base_scoped;rewrite ArithmeticRawReplacementTotalSyntax.base_scoped_rename;cbn [map rename_term];reflexivity. Qed.
Lemma base_scoped_subst P n k E f : subst_formula f (base_scoped P n k E)=base_scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold base_scoped;rewrite ArithmeticRawReplacementTotalSyntax.base_scoped_subst;cbn [map subst_term];reflexivity. Qed.
Definition replaced P n E t x:=raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x].
Lemma replaced_rename P n E t x f : rename_formula f (replaced P n E t x)=replaced (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f x).
Proof. unfold replaced;rewrite raw_rename;cbn [map rename_term];reflexivity. Qed.
Lemma replaced_subst P n E t x f : subst_formula f (replaced P n E t x)=replaced (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f x).
Proof. unfold replaced;rewrite raw_subst;cbn [map subst_term];reflexivity. Qed.
Definition output P n x d y:=fact (output_aux P) (Succ (output_bound P)) (slot WeakTarget) [n;x;d;y].
Lemma output_rename P n x d y f : rename_formula f (output P n x d y)=output (rename_parameters f P) (rename_term f n) (rename_term f x) (rename_term f d) (rename_term f y).
Proof. unfold output;rewrite fact_rename;cbn [map rename_term];rewrite output_bound_rename;reflexivity. Qed.
Lemma output_subst P n x d y f : subst_formula f (output P n x d y)=output (subst_parameters f P) (subst_term f n) (subst_term f x) (subst_term f d) (subst_term f y).
Proof. unfold output;rewrite fact_subst;cbn [map subst_term];rewrite output_bound_subst;reflexivity. Qed.
Definition point P t n k E d s x y:=Imp (base_scoped P n k E)
 (Imp (source P k t d s) (Imp (replaced P n E t x) (Imp (replaced P n E s y) (output P n x d y)))).
Definition at_code P t:=alls 7 (range P) (point (up_parameters 7 P) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k E d s x y : bounded (point P t n k E d s x y).
Proof. unfold point;apply bounded_imp;[apply ArithmeticRawReplacementTotalSyntax.base_scoped_bounded|].
 do 3 (apply bounded_imp;[apply fact_bounded|]);apply fact_bounded. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n k E d s x y f : rename_formula f (point P t n k E d s x y)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f d) (rename_term f s) (rename_term f x) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite base_scoped_rename,source_rename,!replaced_rename,output_rename;reflexivity. Qed.
Lemma point_subst P t n k E d s x y f : subst_formula f (point P t n k E d s x y)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f d) (subst_term f s) (subst_term f x) (subst_term f y).
Proof. unfold point;cbn [subst_formula];rewrite base_scoped_subst,source_subst,!replaced_subst,output_subst;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename,range_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up,range_subst;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

Lemma property_subst P f : subst_formula (lift_subst f) (property P)=property (subst_parameters f P).
Proof. unfold property;rewrite at_subst,parameters_lift;reflexivity. Qed.
Definition source_field G P k t d s i (HF:derives G (source P k t d s)) : derives G (Le (nth i [k;t;d;s] Zero) (input_bound P)).
Proof. apply reflects;exact (field_bound G (input_aux P) (Succ (input_bound P)) (slot WeakTarget) [k;t;d;s] i HF). Defined.
Definition raw_field G P op xs i (HF:derives G (raw P op xs)) : derives G (Le (nth i xs Zero) (bound P)).
Proof. apply reflects;exact (field_bound G (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) (ArithmeticRawReplacementProgram.slot op) xs i HF). Defined.
Definition use_at G P t n k E d s x y (HP:derives G (at_code P t))
 (HE:derives G (base_scoped P n k E)) (HS:derives G (source P k t d s))
 (HX:derives G (replaced P n E t x)) (HY:derives G (replaced P n E s y)) : derives G (output P n x d y).
Proof.
 pose (f:=fun z=>match z with 0=>y|1=>x|2=>s|3=>d|4=>E|5=>k|_=>n end).
 assert (HB:forall z,z<7->derives G (Le (f z) (range P))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold f.
 - eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;s;y] 3 HY)|apply extend_left].
 - eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 3 HX)|apply extend_left].
 - eapply transitive;[exact (source_field G P k t d s 3 HS)|apply extend_right].
 - eapply transitive;[exact (source_field G P k t d s 2 HS)|apply extend_right].
 - eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 1 HX)|apply extend_left].
 - eapply transitive;[exact (source_field G P k t d s 0 HS)|apply extend_right].
 - eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 0 HX)|apply extend_left]. }
 pose proof (assigned 7 G (range P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HE) HS) HX) HY).
Defined.

End ArithmeticRawWeakSyntax.

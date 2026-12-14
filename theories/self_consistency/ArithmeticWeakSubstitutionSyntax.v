(** Bounded source-code invariant for weak single-substitution transport. The original source table supplies both substitution endpoint witnesses; the step descriptor is preserved. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticNormalizedProgram.
Module ArithmeticWeakSubstitutionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup.
Definition source P n t d u:=fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [Succ n;t;d;u].
Lemma source_rename P n t d u f : rename_formula f (source P n t d u)=source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold source;rewrite fact_rename;reflexivity. Qed.
Lemma source_subst P n t d u f : subst_formula f (source P n t d u)=source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold source;rewrite fact_subst;reflexivity. Qed.
Definition scoped P n v:=fact (src_original P) (Succ (src_bound P)) Scope [n;v].
Lemma scoped_rename P n v f : rename_formula f (scoped P n v)=scoped (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold scoped;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_subst P n v f : subst_formula f (scoped P n v)=scoped (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold scoped;rewrite fact_subst;reflexivity. Qed.
Definition substituted P k v t a:=fact (src_original P) (Succ (src_bound P)) Substitute [k;v;t;a].
Lemma substituted_rename P k v t a f : rename_formula f (substituted P k v t a)=substituted (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f a).
Proof. unfold substituted;rewrite fact_rename;reflexivity. Qed.
Lemma substituted_subst P k v t a f : subst_formula f (substituted P k v t a)=substituted (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f a).
Proof. unfold substituted;rewrite fact_subst;reflexivity. Qed.
Definition output P n a d b:=fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [n;a;d;b].
Lemma output_rename P n a d b f : rename_formula f (output P n a d b)=output (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f d) (rename_term f b).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Lemma output_subst P n a d b f : subst_formula f (output P n a d b)=output (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f d) (subst_term f b).
Proof. unfold output;rewrite fact_subst;reflexivity. Qed.
Definition point P t n k v d u a b:=Imp (Le k n) (Imp (scoped P n v)
 (Imp (source P n t d u) (Imp (substituted P k v t a) (Imp (substituted P k v u b) (output P n a d b))))).
Definition at_code P t:=alls 7 (src_bound P) (point (up_parameters 7 P) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k v d u a b : bounded (point P t n k v d u a b).
Proof. unfold point;apply bounded_imp;[constructor|]. do 4 (apply bounded_imp;[apply fact_bounded|]);apply fact_bounded. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n k v d u a b f : rename_formula f (point P t n k v d u a b)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f v) (rename_term f d) (rename_term f u) (rename_term f a) (rename_term f b).
Proof. unfold point;cbn [rename_formula];rewrite scoped_rename,source_rename,!substituted_rename,output_rename;reflexivity. Qed.
Lemma point_subst P t n k v d u a b f : subst_formula f (point P t n k v d u a b)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f v) (subst_term f d) (subst_term f u) (subst_term f a) (subst_term f b).
Proof. unfold point;cbn [subst_formula];rewrite scoped_subst,source_subst,!substituted_subst,output_subst;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P t n k v d u a b (HP:derives G (at_code P t))
 (HK:derives G (Le k n)) (HV:derives G (scoped P n v)) (HS:derives G (source P n t d u))
 (HI:derives G (substituted P k v t a)) (HO:derives G (substituted P k v u b)) : derives G (output P n a d b).
Proof.
 pose (f:=fun z=>match z with 0=>b|1=>a|2=>u|3=>d|4=>v|5=>k|_=>n end).
 assert (HB:forall z,z<7->derives G (Le (f z) (src_bound P))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold f.
 - apply reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Substitute [k;v;u;b] 3 HO).
 - apply reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Substitute [k;v;t;a] 3 HI).
 - apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [Succ n;t;d;u] 3 HS).
 - apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [Succ n;t;d;u] 2 HS).
 - apply reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Scope [n;v] 1 HV).
 - apply reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Substitute [k;v;t;a] 0 HI).
 - apply forget_successor,reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [Succ n;t;d;u] 0 HS). }
 pose proof (assigned 7 G (src_bound P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HV) HS) HI) HO). Defined.

End ArithmeticWeakSubstitutionSyntax.

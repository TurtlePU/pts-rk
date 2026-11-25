(** Bounded source-code induction for original weak reduction through a finite offset. Both annotation fields and the literal reduction descriptor are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticNormalizedProgram.
Module ArithmeticWeakOffsetSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup.
Definition source P n t d u:=fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;d;u].
Lemma source_rename P n t d u f : rename_formula f (source P n t d u)=source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold source;rewrite fact_rename;reflexivity. Qed.
Lemma source_subst P n t d u f : subst_formula f (source P n t d u)=source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold source;rewrite fact_subst;reflexivity. Qed.
Definition shifted P k e t a:=fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a].
Lemma shifted_rename P k e t a f : rename_formula f (shifted P k e t a)=shifted (rename_parameters f P) (rename_term f k) (rename_term f e) (rename_term f t) (rename_term f a).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k e t a f : subst_formula f (shifted P k e t a)=shifted (subst_parameters f P) (subst_term f k) (subst_term f e) (subst_term f t) (subst_term f a).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Definition output P n a d b:=fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [n;a;d;b].
Lemma output_rename P n a d b f : rename_formula f (output P n a d b)=output (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f d) (rename_term f b).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Lemma output_subst P n a d b f : subst_formula f (output P n a d b)=output (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f d) (subst_term f b).
Proof. unfold output;rewrite fact_subst;reflexivity. Qed.
Definition point P t n k e d u a b:=Imp (Le k n) (Imp (Le e (src_bound P))
 (Imp (source P n t d u) (Imp (shifted P k e t a) (Imp (shifted P k e u b) (output P (Add n e) a d b))))).
Definition at_code P t:=alls 7 (Add (src_bound P) (offset_bound P)) (point (up_parameters 7 P) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k e d u a b : bounded (point P t n k e d u a b).
Proof. unfold point;do 2 (apply bounded_imp;[constructor|]);do 3 (apply bounded_imp;[apply fact_bounded|]);apply fact_bounded. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n k e d u a b f : rename_formula f (point P t n k e d u a b)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f e) (rename_term f d) (rename_term f u) (rename_term f a) (rename_term f b).
Proof. unfold point;cbn [rename_formula];rewrite source_rename,!shifted_rename,output_rename;reflexivity. Qed.
Lemma point_subst P t n k e d u a b f : subst_formula f (point P t n k e d u a b)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f e) (subst_term f d) (subst_term f u) (subst_term f a) (subst_term f b).
Proof. unfold point;cbn [subst_formula];rewrite source_subst,!shifted_subst,output_subst;reflexivity. Qed.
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
Definition use_at G P t n k e d u a b (HP:derives G (at_code P t))
 (HK:derives G (Le k n)) (HV:derives G (Le e (src_bound P))) (HS:derives G (source P n t d u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) : derives G (output P (Add n e) a d b).
Proof.
 pose (f:=fun z=>match z with 0=>b|1=>a|2=>u|3=>d|4=>e|5=>k|_=>n end).
 assert (HB:forall z,z<7->derives G (Le (f z) (Add (src_bound P) (offset_bound P)))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold f.
 - eapply transitive;[apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;u;b] 3 HO)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a] 3 HI)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;d;u] 3 HS)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;d;u] 2 HS)|apply extend_right].
 - eapply transitive;[exact HV|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a] 0 HI)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;t;d;u] 0 HS)|apply extend_right]. }
 pose proof (assigned 7 G (Add (src_bound P) (offset_bound P)) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HV) HS) HI) HO). Defined.


End ArithmeticWeakOffsetSyntax.

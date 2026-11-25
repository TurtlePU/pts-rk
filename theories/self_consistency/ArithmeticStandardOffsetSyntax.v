(** Bounded target-code induction for counted Standard offset transport. The exact context is n+e and the original count is retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardProgram ArithmeticHeadOffsetBounds.
Module ArithmeticStandardOffsetSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup.
Definition base P:=Add (old_standard_bound P) (offset_bound P).
Definition source P n t j u:=ArithmeticStandardProgram.fact (old_standard_bound P) (old_standard_table P) n t j u.
Lemma source_bounded P n t j u : bounded (source P n t j u).
Proof. apply ArithmeticStandardProgram.fact_bounded. Qed.
Lemma source_rename P n t j u f : rename_formula f (source P n t j u)=source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold source;rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma source_subst P n t j u f : subst_formula f (source P n t j u)=source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold source;rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Definition scope P n u:=fact (scope_table P) (Succ (scope_bound P)) Scope [n;u].
Lemma scope_bounded P n u : bounded (scope P n u).
Proof. apply fact_bounded. Qed.
Lemma scope_rename P n u f : rename_formula f (scope P n u)=scope (rename_parameters f P) (rename_term f n) (rename_term f u).
Proof. unfold scope;rewrite fact_rename;reflexivity. Qed.
Lemma scope_subst P n u f : subst_formula f (scope P n u)=scope (subst_parameters f P) (subst_term f n) (subst_term f u).
Proof. unfold scope;rewrite fact_subst;reflexivity. Qed.
Definition shifted P k e t a:=fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a].
Lemma shifted_bounded P k e t a : bounded (shifted P k e t a).
Proof. apply fact_bounded. Qed.
Lemma shifted_rename P k e t a f : rename_formula f (shifted P k e t a)=shifted (rename_parameters f P) (rename_term f k) (rename_term f e) (rename_term f t) (rename_term f a).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k e t a f : subst_formula f (shifted P k e t a)=shifted (subst_parameters f P) (subst_term f k) (subst_term f e) (subst_term f t) (subst_term f a).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Definition output P n e a j b:=ArithmeticStandardProgram.fact (new_standard_bound P) (new_standard_table P) (Add n e) a j b.
Lemma output_bounded P n e a j b : bounded (output P n e a j b).
Proof. apply ArithmeticStandardProgram.fact_bounded. Qed.
Lemma output_rename P n e a j b f : rename_formula f (output P n e a j b)=output (rename_parameters f P) (rename_term f n) (rename_term f e) (rename_term f a) (rename_term f j) (rename_term f b).
Proof. unfold output;rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma output_subst P n e a j b f : subst_formula f (output P n e a j b)=output (subst_parameters f P) (subst_term f n) (subst_term f e) (subst_term f a) (subst_term f j) (subst_term f b).
Proof. unfold output;rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Definition point P u n k e t j a b:=Imp (Le k n) (Imp (Le e (src_bound P)) (Imp (scope P n u) (Imp (source P n t j u)
 (Imp (shifted P k e t a) (Imp (shifted P k e u b) (output P n e a j b)))))).
Definition at_code P u:=alls 7 (base P) (point (up_parameters 7 P) (up 7 u) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P u n k e t j a b : bounded (point P u n k e t j a b).
Proof. do 2 (apply bounded_imp;[constructor|]);apply bounded_imp;[apply scope_bounded|apply bounded_imp;[apply source_bounded|apply bounded_imp;[apply shifted_bounded|apply bounded_imp;[apply shifted_bounded|apply output_bounded]]]]. Qed.
Lemma at_bounded P u : bounded (at_code P u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P u n k e t j a b f : rename_formula f (point P u n k e t j a b)=point (rename_parameters f P) (rename_term f u) (rename_term f n) (rename_term f k) (rename_term f e) (rename_term f t) (rename_term f j) (rename_term f a) (rename_term f b).
Proof. unfold point;cbn [rename_formula];rewrite source_rename,scope_rename,!shifted_rename,output_rename;reflexivity. Qed.
Lemma point_subst P u n k e t j a b f : subst_formula f (point P u n k e t j a b)=point (subst_parameters f P) (subst_term f u) (subst_term f n) (subst_term f k) (subst_term f e) (subst_term f t) (subst_term f j) (subst_term f a) (subst_term f b).
Proof. unfold point;cbn [subst_formula];rewrite source_subst,scope_subst,!shifted_subst,output_subst;reflexivity. Qed.
Lemma at_rename P u f : rename_formula f (at_code P u)=at_code (rename_parameters f P) (rename_term f u).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P u f : subst_formula f (at_code P u)=at_code (subst_parameters f P) (subst_term f u).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P u : inst u (property P)=at_code P u.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition source_field G P n t j u z (HF:derives G (source P n t j u)) : derives G (Le (nth z [n;t;j;u] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (old_standard_table P) (Succ (old_standard_bound P)) Context [n;t;j;u] z HF)|apply extend_right]. Defined.
Definition shift_field G P k e t a z (HF:derives G (shifted P k e t a)) : derives G (Le (nth z [k;e;t;a] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;e;t;a] z HF)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition root_bound G P n k e t j u a b (HM:derives G (conditions P))
 (HF:derives G (source P n t j u)) (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) :
 derives G (Le (ArithmeticStandardProgram.query (Add n e) a j b) (new_standard_bound P)).
Proof. exact (ArithmeticHeadOffsetBounds.root_bound G (head_setup P) (old_standard_bound P) (old_standard_table P)
 (new_standard_bound P) n k e t j u a b (standard_capacity G P HM) HF HI HO). Defined.
Definition use_at G P u n k e t j a b (HA:derives G (at_code P u))
 (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P))) (HS:derives G (scope P n u)) (HF:derives G (source P n t j u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) : derives G (output P n e a j b).
Proof.
 pose (v:=fun z=>match z with 0=>b|1=>a|2=>j|3=>t|4=>e|5=>k|_=>n end).
 assert (HB:forall z,z<7->derives G (Le (v z) (base P))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold v;
 [exact (shift_field G P k e u b 3 HO)|exact (shift_field G P k e t a 3 HI)|exact (source_field G P n t j u 2 HF)|
 exact (source_field G P n t j u 1 HF)|exact (shift_field G P k e t a 1 HI)|exact (shift_field G P k e t a 0 HI)|exact (source_field G P n t j u 0 HF)]. }
 pose proof (assigned 7 G (base P) _ v HB HA) as D;rewrite point_subst,parameters_assign,assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HK) HD) HS) HF) HI) HO). Defined.
Definition prior_value G P u v (HP:derives G (before (property P) u)) (HV:derives G (Le (Succ v) u)) : derives G (at_code P v).
Proof. pose proof (use_row G _ u v HP HV) as D;rewrite property_inst in D;exact D. Defined.

End ArithmeticStandardOffsetSyntax.

(** Bounded head-count induction for prepending an original counted path to Standard. The output count is exactly the sum, with an explicit supplied numeric capacity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticStandardHeadPrependSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition point N V H W S h n t z j u:=Imp (Le (Add h j) N) (Imp (Le u N)
 (Imp (ArithmeticHeadPathProgram.fact V H n t h z) (Imp (ArithmeticStandardProgram.fact W S n z j u)
 (ArithmeticStandardProgram.fact W S n t (Add h j) u)))).
Definition at_code N V H W S h:=alls 5 (Add V W)
 (point (up 5 N) (up 5 V) (up 5 H) (up 5 W) (up 5 S) (up 5 h) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property N V H W S:=at_code (shift_term N) (shift_term V) (shift_term H) (shift_term W) (shift_term S) (Var 0).
Lemma point_bounded N V H W S h n t z j u : bounded (point N V H W S h n t z j u).
Proof. unfold point;do 2 (apply bounded_imp;[constructor|]);apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply bounded_imp;apply ArithmeticStandardProgram.fact_bounded]. Qed.
Lemma at_bounded N V H W S h : bounded (at_code N V H W S h).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename N V H W S h n t z j u f : rename_formula f (point N V H W S h n t z j u)=point (rename_term f N) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S) (rename_term f h) (rename_term f n) (rename_term f t) (rename_term f z) (rename_term f j) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.fact_rename,!ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma at_rename N V H W S h f : rename_formula f (at_code N V H W S h)=at_code (rename_term f N) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S) (rename_term f h).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst N V H W S h n t z j u f : subst_formula f (point N V H W S h n t z j u)=point (subst_term f N) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f S) (subst_term f h) (subst_term f n) (subst_term f t) (subst_term f z) (subst_term f j) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.fact_subst,!ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma at_subst N V H W S h f : subst_formula f (at_code N V H W S h)=at_code (subst_term f N) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f S) (subst_term f h).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.

Lemma property_inst N V H W S h : inst h (property N V H W S)=at_code N V H W S h.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename N V H W S f : rename_formula (lift_rename f) (property N V H W S)=property (rename_term f N) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property N V H W S : past (property N V H W S)=before (property (shift_term N) (shift_term V) (shift_term H) (shift_term W) (shift_term S)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.

Definition head_field G V H W n t h z k (HF:derives G (ArithmeticHeadPathProgram.fact V H n t h z)) : derives G (Le (nth k [n;t;h;z] Zero) (Add V W)).
Proof. eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;h;z] k HF)|apply extend_right]. Defined.
Definition standard_field G V W S n z j u k (HF:derives G (ArithmeticStandardProgram.fact W S n z j u)) : derives G (Le (nth k [n;z;j;u] Zero) (Add V W)).
Proof. eapply transitive;[apply reflects;exact (field_bound G S (Succ W) Context [n;z;j;u] k HF)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition use_at G N V H W S h n t z j u (HP:derives G (at_code N V H W S h))
 (BC:derives G (Le (Add h j) N)) (BU:derives G (Le u N))
 (HH:derives G (ArithmeticHeadPathProgram.fact V H n t h z)) (HS:derives G (ArithmeticStandardProgram.fact W S n z j u)) :
 derives G (ArithmeticStandardProgram.fact W S n t (Add h j) u).
Proof.
 pose (f:=fun z0=>match z0 with 0=>u|1=>j|2=>z|3=>t|_=>n end).
 assert (HB:forall k,k<5->derives G (Le (f k) (Add V W))).
 { intros [|[|[|[|[|k]]]]] HK;try lia;unfold f;
 [exact (standard_field G V W S n z j u 3 HS)|exact (standard_field G V W S n z j u 2 HS)|
 exact (head_field G V H W n t h z 3 HH)|exact (head_field G V H W n t h z 1 HH)|exact (head_field G V H W n t h z 0 HH)]. }
 pose proof (assigned 5 G (Add V W) _ f HB HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D BC) BU) HH) HS).
Defined.
Definition prior_value G N V H W S h i (HP:derives G (before (property N V H W S) h)) (HI:derives G (Le (Succ i) h)) : derives G (at_code N V H W S i).
Proof. pose proof (use_row G _ h i HP HI) as D;rewrite property_inst in D;exact D. Defined.

End ArithmeticStandardHeadPrependSyntax.

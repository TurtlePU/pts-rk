(** Bounded counting certificates and the original Scope induction interface. The existential count is positive and bounded by the term code; it records the exact recursive structural size. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTermNodesProgram.
Module ArithmeticTermNodesSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition result V H t:=BEx t (And (Le (Succ Zero) (Var 0))
 (ArithmeticTermNodesProgram.fact (shift_term V) (shift_term H) (shift_term t) (Var 0))).
Lemma result_bounded V H t : bounded (result V H t).
Proof. apply bounded_ex,bounded_and;[constructor|apply ArithmeticTermNodesProgram.fact_bounded]. Qed.
Lemma result_rename V H t f : rename_formula f (result V H t)=result (rename_term f V) (rename_term f H) (rename_term f t).
Proof.
 unfold result,BEx;cbn [rename_formula rename_term];rewrite ArithmeticTermNodesProgram.fact_rename;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity.
Qed.
Lemma result_subst V H t f : subst_formula f (result V H t)=result (subst_term f V) (subst_term f H) (subst_term f t).
Proof.
 unfold result,BEx;cbn [subst_formula subst_term];rewrite ArithmeticTermNodesProgram.fact_subst;
 cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity.
Qed.
Definition introduce G V H t s (HB:derives G (Le s t)) (HP:derives G (Le (Succ Zero) s))
 (HF:derives G (ArithmeticTermNodesProgram.fact V H t s)) : derives G (result V H t).
Proof.
 apply (ex_intro _ _ s);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticTermNodesProgram.fact_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HB|apply and_intro;[exact HP|exact HF]].
Defined.
Definition input_equal G V H t u (HE:derives G (Eq t u)) (HF:derives G (result V H t)) : derives G (result V H u).
Proof.
 pose proof (eq_subst G t u (result (shift_term V) (shift_term H) (Var 0))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D HE HF).
Defined.
Definition point W T V S t n:=Imp (fact T (Succ W) Scope [n;t]) (result V S t).
Definition at_code W T V S t:=alls 1 W (point (up 1 W) (up 1 T) (up 1 V) (up 1 S) (up 1 t) (Var 0)).
Definition property W T V S:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term S) (Var 0).
Lemma point_bounded W T V S t n : bounded (point W T V S t n).
Proof. apply bounded_imp;[apply fact_bounded|apply result_bounded]. Qed.
Lemma at_bounded W T V S t : bounded (at_code W T V S t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W T V S t n f : rename_formula f (point W T V S t n)=
 point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f S) (rename_term f t) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,result_rename;reflexivity. Qed.
Lemma point_subst W T V S t n f : subst_formula f (point W T V S t n)=
 point (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f S) (subst_term f t) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,result_subst;reflexivity. Qed.
Lemma at_rename W T V S t f : rename_formula f (at_code W T V S t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f S) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T V S t f : subst_formula f (at_code W T V S t)=
 at_code (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f S) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V S t : inst t (property W T V S)=at_code W T V S t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V S f : rename_formula (lift_rename f) (property W T V S)=
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f S).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V S : past (property W T V S)=
 before (property (shift_term W) (shift_term T) (shift_term V) (shift_term S)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T V S t n (HA:derives G (at_code W T V S t))
 (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (result V S t).
Proof.
 pose (a:=fun _ : nat=>n).
 assert (HB:forall z,z<1->derives G (Le (a z) W)).
 { intros z Hz;unfold a;apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 0 HF). }
 pose proof (assigned 1 G W _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ K HF).
Defined.
Definition prior_value G W T V S t a (HP:derives G (before (property W T V S) t))
 (HA:derives G (Le (Succ a) t)) : derives G (at_code W T V S a).
Proof. pose proof (use_row G _ t a HP HA) as K;rewrite property_inst in K;exact K. Defined.

End ArithmeticTermNodesSyntax.

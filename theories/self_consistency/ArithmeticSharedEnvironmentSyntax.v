(** The bounded invariant transports the two literal shared environment operations. Its recursive measure is the actual environment code. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors.
Module ArithmeticSharedEnvironmentSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.
Definition get_point W T U E i v:=Imp (fact T (Succ W) Get [E;i;v]) (fact U (Succ W) Get [E;i;v]).
Definition map_point W T U E F:=Imp (fact T (Succ W) Map [E;F]) (fact U (Succ W) Map [E;F]).
Definition get_at W T U E:=alls 2 W (get_point (up 2 W) (up 2 T) (up 2 U) (up 2 E) (Var 1) (Var 0)).
Definition map_at W T U E:=alls 1 W (map_point (up 1 W) (up 1 T) (up 1 U) (up 1 E) (Var 0)).
Definition at_code W T U E:=And (get_at W T U E) (map_at W T U E).
Definition property W T U:=at_code (shift_term W) (shift_term T) (shift_term U) (Var 0).
Lemma get_point_rename W T U E i v f : rename_formula f (get_point W T U E i v)=get_point (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f E) (rename_term f i) (rename_term f v).
Proof. unfold get_point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma get_point_subst W T U E i v s : subst_formula s (get_point W T U E i v)=get_point (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s E) (subst_term s i) (subst_term s v).
Proof. unfold get_point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma get_point_bounded W T U E i v : bounded (get_point W T U E i v).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma map_point_rename W T U E F f : rename_formula f (map_point W T U E F)=map_point (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f E) (rename_term f F).
Proof. unfold map_point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma map_point_subst W T U E F s : subst_formula s (map_point W T U E F)=map_point (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s E) (subst_term s F).
Proof. unfold map_point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma map_point_bounded W T U E F : bounded (map_point W T U E F).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma get_at_bounded W T U E : bounded (get_at W T U E).
Proof. apply alls_bounded,get_point_bounded. Qed.
Lemma get_at_rename W T U E f : rename_formula f (get_at W T U E)=get_at (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f E).
Proof. unfold get_at;rewrite all_block_rename,get_point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma get_at_subst W T U E s : subst_formula s (get_at W T U E)=get_at (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s E).
Proof. unfold get_at;rewrite ArithmeticUniversalBlocks.block_subst,get_point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma map_at_bounded W T U E : bounded (map_at W T U E).
Proof. apply alls_bounded,map_point_bounded. Qed.
Lemma map_at_rename W T U E f : rename_formula f (map_at W T U E)=map_at (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f E).
Proof. unfold map_at;rewrite all_block_rename,map_point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma map_at_subst W T U E s : subst_formula s (map_at W T U E)=map_at (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s E).
Proof. unfold map_at;rewrite ArithmeticUniversalBlocks.block_subst,map_point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_rename W T U E f : rename_formula f (at_code W T U E)=at_code (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f E).
Proof. unfold at_code;cbn [rename_formula];rewrite get_at_rename,map_at_rename;reflexivity. Qed.
Lemma at_subst W T U E s : subst_formula s (at_code W T U E)=at_code (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s E).
Proof. unfold at_code;cbn [subst_formula];rewrite get_at_subst,map_at_subst;reflexivity. Qed.
Lemma at_bounded W T U E : bounded (at_code W T U E).
Proof. apply bounded_and;[apply get_at_bounded|apply map_at_bounded]. Qed.
Lemma property_inst W T U E : inst E (property W T U)=at_code W T U E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T U f : rename_formula (lift_rename f) (property W T U)=property (rename_term f W) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T U : past (property W T U)=before (property (shift_term W) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_get G W T U E i v (HP:derives G (at_code W T U E))
 (HF:derives G (fact T (Succ W) Get [E;i;v])) : derives G (fact U (Succ W) Get [E;i;v]).
Proof.
 pose (s:=fun z=>match z with 0=>v|_=>i end).
 assert (HB:forall z,z<2->derives G (Le (s z) W)).
 { intros [|[|z]] Hz;try lia;unfold s.
 - exact (ArithmeticRawReplacementConstructors.recursive_field G W T Get [E;i;v] 2 HF).
 - exact (ArithmeticRawReplacementConstructors.recursive_field G W T Get [E;i;v] 1 HF). }
 pose proof (assigned 2 G W _ s HB (and_left _ _ _ HP)) as D.
 rewrite get_point_subst,!assign_up in D;exact (imp_elim _ _ _ D HF).
Defined.
Definition use_map G W T U E F (HP:derives G (at_code W T U E))
 (HF:derives G (fact T (Succ W) Map [E;F])) : derives G (fact U (Succ W) Map [E;F]).
Proof.
 assert (HB:forall z,z<1->derives G (Le ((fun _=>F) z) W)).
 { intros;exact (ArithmeticRawReplacementConstructors.recursive_field G W T Map [E;F] 1 HF). }
 pose proof (assigned 1 G W _ (fun _=>F) HB (and_right _ _ _ HP)) as D.
 rewrite map_point_subst,!assign_up in D;exact (imp_elim _ _ _ D HF).
Defined.
Definition prior_value G W T U E a (HP:derives G (before (property W T U) E))
 (HA:derives G (Le (Succ a) E)) : derives G (at_code W T U a).
Proof. pose proof (use_row G _ E a HP HA) as D;rewrite property_inst in D;exact D. Defined.

End ArithmeticSharedEnvironmentSyntax.

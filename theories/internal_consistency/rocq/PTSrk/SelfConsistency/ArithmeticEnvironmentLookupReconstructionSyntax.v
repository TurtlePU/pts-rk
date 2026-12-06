(** Pure environment lookup can be reconstructed in any actual target model whose bound contains its head. The source and target external tables may differ. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticEnvironmentLookupReconstructionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Lemma query_rename op xs rho : rename_term rho (query op xs)=query op (map (rename_term rho) xs).
Proof. unfold query;apply invoke_rename. Qed.
Lemma query_subst op xs rho : subst_term rho (query op xs)=query op (map (subst_term rho) xs).
Proof. unfold query;apply invoke_subst. Qed.
Definition point T W U V E i v:=Imp (fact T (Succ W) EnvGet [E;i;v])
 (Imp (Le (query EnvGet [E;i;v]) V) (And (Le (Succ v) E) (fact U (Succ V) EnvGet [E;i;v]))).
Definition at_code T W U V E:=alls 2 W
 (point (up 2 T) (up 2 W) (up 2 U) (up 2 V) (up 2 E) (Var 1) (Var 0)).
Definition property T W U V:=at_code (shift_term T) (shift_term W) (shift_term U) (shift_term V) (Var 0).
Lemma point_bounded T W U V E i v : bounded (point T W U V E i v).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply bounded_and;[constructor|apply fact_bounded]]]. Qed.
Lemma point_rename T W U V E i v rho : rename_formula rho (point T W U V E i v)=
 point (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho V) (rename_term rho E) (rename_term rho i) (rename_term rho v).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,query_rename;reflexivity. Qed.
Lemma point_subst T W U V E i v rho : subst_formula rho (point T W U V E i v)=
 point (subst_term rho T) (subst_term rho W) (subst_term rho U) (subst_term rho V) (subst_term rho E) (subst_term rho i) (subst_term rho v).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite !fact_subst,query_subst;reflexivity. Qed.
Lemma at_bounded T W U V E : bounded (at_code T W U V E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename T W U V E rho : rename_formula rho (at_code T W U V E)=
 at_code (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho V) (rename_term rho E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst T W U V E rho : subst_formula rho (at_code T W U V E)=
 at_code (subst_term rho T) (subst_term rho W) (subst_term rho U) (subst_term rho V) (subst_term rho E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst T W U V E : inst E (property T W U V)=at_code T W U V E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename T W U V rho : rename_formula (lift_rename rho) (property T W U V)=
 property (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho V).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property T W U V : past (property T W U V)=
 before (property (shift_term T) (shift_term W) (shift_term U) (shift_term V)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G T W U V E X (HP:derives G (before (property T W U V) E))
 (HX:derives G (Le (Succ X) E)) : derives G (at_code T W U V X).
Proof. pose proof (use_row G _ E X HP HX) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G T W U V E i v (HP:derives G (at_code T W U V E))
 (HF:derives G (fact T (Succ W) EnvGet [E;i;v]))
 (HB:derives G (Le (query EnvGet [E;i;v]) V)) : derives G (And (Le (Succ v) E) (fact U (Succ V) EnvGet [E;i;v])).
Proof.
 assert (BI:derives G (Le i W)) by (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvGet) [E;i;v] 1 HF)).
 assert (BV:derives G (Le v W)) by (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvGet) [E;i;v] 2 HF)).
 pose proof (assigned 2 G W _ (fun z=>match z with 0=>v|_=>i end)
   ltac:(intros [|[|z]] Hz;try lia;assumption) HP) as H.
 rewrite point_subst,!assign_up in H;cbn [subst_term] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.

End ArithmeticEnvironmentLookupReconstructionSyntax.

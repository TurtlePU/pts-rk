(** Construct the finite paired-readback output graph and its universal shift law from actual input models. No target transport or target model is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax ArithmeticEnvironmentReadbackShift ArithmeticReadbackShiftSetup ArithmeticHereditaryFacts ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.
Module ArithmeticConstructedEnvironmentReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition instance Q W L V H M:=ArithmeticEnvironmentReadbackShiftSetup.EnvironmentReadbackShiftParameters Q W L V H M.
Definition size W V:=
 let a:=Succ (Add (Add W V) (binary GExtend V (unary TVar Zero))) in
 ArithmeticEnvironmentReadbackProgram.query a a a a.
Definition cap W V:=ArithmeticFiniteSetActions.capacity (Succ (size W V)).
Lemma instance_rename Q W L V H M f :
 ArithmeticEnvironmentReadbackShiftSetup.rename_parameters f (instance Q W L V H M)=
 instance (ArithmeticReadbackShiftSetup.rename_parameters f Q) (rename_term f W) (rename_term f L) (rename_term f V) (rename_term f H) (rename_term f M).
Proof. reflexivity. Qed.
Lemma size_rename W V f : rename_term f (size W V)=size (rename_term f W) (rename_term f V).
Proof. unfold size;rewrite ArithmeticEnvironmentReadbackProgram.query_rename;reflexivity. Qed.
Lemma cap_rename W V f : rename_term f (cap W V)=cap (rename_term f W) (rename_term f V).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite size_rename;reflexivity. Qed.
Lemma instance_subst Q W L V H M f :
 ArithmeticEnvironmentReadbackShiftSetup.subst_parameters f (instance Q W L V H M)=
 instance (ArithmeticReadbackShiftSetup.subst_parameters f Q) (subst_term f W) (subst_term f L) (subst_term f V) (subst_term f H) (subst_term f M).
Proof. reflexivity. Qed.
Lemma size_subst W V f : subst_term f (size W V)=size (subst_term f W) (subst_term f V).
Proof. unfold size;rewrite ArithmeticEnvironmentReadbackProgram.query_subst;reflexivity. Qed.
Lemma cap_subst W V f : subst_term f (cap W V)=cap (subst_term f W) (subst_term f V).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite size_subst;reflexivity. Qed.
Definition target_model Q W V M:=ArithmeticEnvironmentReadbackProgram.model (size W V)
 (ArithmeticReadbackShiftSetup.out_aux Q) (Succ (ArithmeticReadbackShiftSetup.out_aux_bound Q)) M (Succ (size W V)).
Definition law Q W L V H M:=All (ArithmeticEnvironmentReadbackShiftSyntax.property (instance Q W L V H M)).
Definition point Q W L V H M:=And (target_model Q W V M) (law Q W L V H M).
Lemma target_model_rename Q W V M f : rename_formula f (target_model Q W V M)=target_model (ArithmeticReadbackShiftSetup.rename_parameters f Q) (rename_term f W) (rename_term f V) (rename_term f M).
Proof. unfold target_model;rewrite ArithmeticEnvironmentReadbackProgram.model_rename;cbn [rename_term];rewrite !size_rename;reflexivity. Qed.
Lemma law_rename Q W L V H M f : rename_formula f (law Q W L V H M)=law (ArithmeticReadbackShiftSetup.rename_parameters f Q) (rename_term f W) (rename_term f L) (rename_term f V) (rename_term f H) (rename_term f M).
Proof. unfold law;cbn [rename_formula];rewrite ArithmeticEnvironmentReadbackShiftSyntax.property_rename,instance_rename;reflexivity. Qed.
Lemma point_rename Q W L V H M f : rename_formula f (point Q W L V H M)=point (ArithmeticReadbackShiftSetup.rename_parameters f Q) (rename_term f W) (rename_term f L) (rename_term f V) (rename_term f H) (rename_term f M).
Proof. unfold point;cbn [rename_formula];rewrite target_model_rename,law_rename;reflexivity. Qed.
Lemma target_model_subst Q W V M f : subst_formula f (target_model Q W V M)=target_model (ArithmeticReadbackShiftSetup.subst_parameters f Q) (subst_term f W) (subst_term f V) (subst_term f M).
Proof. unfold target_model;rewrite ArithmeticEnvironmentReadbackProgram.model_subst;cbn [subst_term];rewrite !size_subst;reflexivity. Qed.
Lemma law_subst Q W L V H M f : subst_formula f (law Q W L V H M)=law (ArithmeticReadbackShiftSetup.subst_parameters f Q) (subst_term f W) (subst_term f L) (subst_term f V) (subst_term f H) (subst_term f M).
Proof. unfold law;cbn [subst_formula];unfold ArithmeticEnvironmentReadbackShiftSyntax.property;rewrite ArithmeticEnvironmentReadbackShiftSyntax.at_subst,ArithmeticEnvironmentReadbackShiftSetup.parameters_lift,instance_subst;reflexivity. Qed.
Lemma point_subst Q W L V H M f : subst_formula f (point Q W L V H M)=point (ArithmeticReadbackShiftSetup.subst_parameters f Q) (subst_term f W) (subst_term f L) (subst_term f V) (subst_term f H) (subst_term f M).
Proof. unfold point;cbn [subst_formula];rewrite target_model_subst,law_subst;reflexivity. Qed.
Definition package Q W L V H:=BEx (cap W V)
 (point (ArithmeticReadbackShiftSetup.rename_parameters Datatypes.S Q) (shift_term W) (shift_term L) (shift_term V) (shift_term H) (Var 0)).
Lemma package_rename Q W L V H f : rename_formula f (package Q W L V H)=package
 (ArithmeticReadbackShiftSetup.rename_parameters f Q) (rename_term f W) (rename_term f L) (rename_term f V) (rename_term f H).
Proof. unfold package,BEx;cbn [rename_formula];rewrite point_rename,ArithmeticReadbackShiftSetup.parameters_shift,!rename_shift,cap_rename;reflexivity. Qed.
Definition introduce G Q W L V H M
 (BM:derives G (Le M (cap W V))) (HP:derives G (point Q W L V H M)) : derives G (package Q W L V H).
Proof.
 apply (ex_intro _ _ M);unfold inst;cbn [subst_formula];rewrite point_subst,ArithmeticReadbackShiftSetup.parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption.
Defined.
Definition from_models G Q W L V H M
 (HQ:derives G (ArithmeticReadbackShiftSetup.conditions Q))
 (HL:derives G (ArithmeticEnvironmentReadbackProgram.model W (ArithmeticReadbackShiftSetup.src_aux Q) (Succ (ArithmeticReadbackShiftSetup.src_bound Q)) L (Succ W)))
 (HH:derives G (ArithmeticHereditaryFacts.model V (ArithmeticReadbackShiftSetup.shift_table Q) (Succ (ArithmeticReadbackShiftSetup.shift_bound Q)) H (Succ V)))
 (HM:derives G (target_model Q W V M))
 (BM:derives G (Le M (cap W V))) : derives G (package Q W L V H).
Proof.
 eapply introduce;[exact BM|apply and_intro;[exact HM|]].
 apply ArithmeticEnvironmentReadbackShift.all_shift.
 apply and_intro;[exact HQ|apply and_intro;[exact HL|apply and_intro;[exact HH|exact HM]]].
Defined.
Definition construct G Q W L V H
 (HQ:derives G (ArithmeticReadbackShiftSetup.conditions Q))
 (HL:derives G (ArithmeticEnvironmentReadbackProgram.model W (ArithmeticReadbackShiftSetup.src_aux Q) (Succ (ArithmeticReadbackShiftSetup.src_bound Q)) L (Succ W)))
 (HH:derives G (ArithmeticHereditaryFacts.model V (ArithmeticReadbackShiftSetup.shift_table Q) (Succ (ArithmeticReadbackShiftSetup.shift_bound Q)) H (Succ V))) :
 derives G (package Q W L V H).
Proof.
 pose proof (renaming _ _ Datatypes.S HQ) as PQ;rewrite ArithmeticReadbackShiftSetup.conditions_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite ArithmeticEnvironmentReadbackProgram.model_rename in PL;cbn [rename_term] in PL.
 pose proof (renaming _ _ Datatypes.S HH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH;cbn [rename_term] in PH.
 pose proof (ArithmeticEnvironmentReadbackProgram.exists_model G (size W V) (ArithmeticReadbackShiftSetup.out_aux Q) (Succ (ArithmeticReadbackShiftSetup.out_aux_bound Q)) (Succ (size W V))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !size_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply from_models;[relax PQ|relax PL|relax PH|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 17
 (let Q:=ArithmeticReadbackShiftSetup.ReadbackShiftParameters (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) in
 let W:=Var 3 in let L:=Var 2 in let V:=Var 1 in let H:=Var 0 in
 Imp (ArithmeticReadbackShiftSetup.conditions Q)
 (Imp (ArithmeticEnvironmentReadbackProgram.model W (ArithmeticReadbackShiftSetup.src_aux Q) (Succ (ArithmeticReadbackShiftSetup.src_bound Q)) L (Succ W))
 (Imp (ArithmeticHereditaryFacts.model V (ArithmeticReadbackShiftSetup.shift_table Q) (Succ (ArithmeticReadbackShiftSetup.shift_bound Q)) H (Succ V))
 (package Q W L V H)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 17 apply all_intro;do 3 apply imp_intro;eapply construct;[apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticConstructedEnvironmentReadback.

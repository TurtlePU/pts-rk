(** Inverting an accepted paired environment exposes the actual paired tail, entry readback and certificate bound. Neither entry existence nor readback success is assumed separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackProgram ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticWitnessAssignments ArithmeticTreeDeductions ArithmeticTreeCodes.
Module ArithmeticEnvironmentReadbackView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.ArithmeticEnvironmentReadbackProgram ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition point T d L h n E a F b H v c:=And (Eq F (binary GExtend H v))
 (And (fact L h n E H b)
 (And (ArithmeticCheckerFacts.fact T d (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;a;c;v]) (Le c b))).
Definition result W T d L n E a F b:=exists_block 3 W
 (point (up 3 T) (up 3 d) (up 3 L) (Succ (up 3 W)) (up 3 n) (up 3 E) (up 3 a) (up 3 F) (up 3 b) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded T d L h n E a F b H v c : bounded (point T d L h n E a F b H v c).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|constructor]]]. Qed.
Lemma result_bounded W T d L n E a F b : bounded (result W T d L n E a F b).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,point_bounded. Qed.
Lemma point_rename T d L h n E a F b H v c f : rename_formula f (point T d L h n E a F b H v c)=point (rename_term f T) (rename_term f d) (rename_term f L) (rename_term f h) (rename_term f n) (rename_term f E) (rename_term f a) (rename_term f F) (rename_term f b) (rename_term f H) (rename_term f v) (rename_term f c).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,fact_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_subst T d L h n E a F b H v c f : subst_formula f (point T d L h n E a F b H v c)=point (subst_term f T) (subst_term f d) (subst_term f L) (subst_term f h) (subst_term f n) (subst_term f E) (subst_term f a) (subst_term f F) (subst_term f b) (subst_term f H) (subst_term f v) (subst_term f c).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma result_rename W T d L n E a F b f : rename_formula f (result W T d L n E a F b)=
 result (rename_term f W) (rename_term f T) (rename_term f d) (rename_term f L) (rename_term f n) (rename_term f E) (rename_term f a) (rename_term f F) (rename_term f b).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G W T d L n E a F b H v c
 (BH:derives G (Le H W)) (BV:derives G (Le v W)) (BC:derives G (Le c W))
 (HE:derives G (Eq F (binary GExtend H v))) (HP:derives G (fact L (Succ W) n E H b))
 (HR:derives G (ArithmeticCheckerFacts.fact T d (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;a;c;v]))
 (HG:derives G (Le c b)) : derives G (result W T d L n E a F b).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>c|1=>v|_=>H end)).
 - intros [|[|[|z]]] Hz;try lia;assumption.
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact HE|apply and_intro;[exact HP|apply and_intro;assumption]].
Defined.
Definition empty_case G W T d L h n E a F b A :
 branch empty_rule G W T d L h (query n (binary GExtend E a) F b) A.
Proof.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>pose proof (argument C empty_rule T d L h Context
 [Var 0;atom GEmpty;atom GEmpty;Var 1] [n;binary GExtend E a;F;b] 1 eq_refl (here _ _)) as HE end.
 cbn [nth] in HE;unfold up in HE;rewrite binary_rename in HE.
 eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact HE].
Defined.
Definition extension_case G W T d L n E a F b :
 branch extension_rule G W T d L (Succ W) (query n (binary GExtend E a) F b) (result W T d L n E a F b).
Proof.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C extension_rule T d L (Succ W) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;binary GExtend E a;F;b] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C extension_rule T d L (Succ W) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;binary GExtend E a;F;b] 1 eq_refl (here _ _)) as HE;
 pose proof (argument C extension_rule T d L (Succ W) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;binary GExtend E a;F;b] 2 eq_refl (here _ _)) as HF;
 pose proof (argument C extension_rule T d L (Succ W) Context
 [Var 0;binary GExtend (Var 1) (Var 4);binary GExtend (Var 2) (Var 5);Var 3] [n;binary GExtend E a;F;b] 3 eq_refl (here _ _)) as HB;
 pose proof (recursive_premise C extension_rule T d L (Succ W) (query n (binary GExtend E a) F b)
 0 Context [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
 pose proof (external_premise C extension_rule T d L (Succ W) (query n (binary GExtend E a) F b)
 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 4;Var 6;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HR;
 pose proof (ArithmeticRelativeHornArguments.tests C extension_rule T d L (Succ W) (query n (binary GExtend E a) F b) (here _ _)) as HG
 end.
 cbn [nth] in HN,HE,HF,HB;unfold up in HE;rewrite binary_rename in HE.
 eapply (introduce _ _ _ _ _ _ _ _ _ _ (Var 2) (Var 5) (Var 6)).
 - apply under;exact (variable_bound 7 W G 2 ltac:(lia)).
 - apply under;exact (variable_bound 7 W G 5 ltac:(lia)).
 - apply under;exact (variable_bound 7 W G 6 ltac:(lia)).
 - apply symmetry;exact HF.
 - eapply transport;[|exact HP];split;[exact HN|split;[eapply binary_first;exact HE|split;[apply eq_reflexivity|split;[exact HB|exact tt]]]].
 - eapply transport;[|exact HR];split;[exact HN|split;[eapply binary_second;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply right_equality;[exact HB|eapply and_left;exact HG].
Defined.
Definition extension_view G W T d L n E a F b (HM:derives G (model W T d L (Succ W)))
 (HF:derives G (fact L (Succ W) n (binary GExtend E a) F b)) : derives G (result W T d L n E a F b).
Proof. eapply cases;[|exact HM|exact HF];split;[apply empty_case|split;[apply extension_case|exact tt]]. Defined.

End ArithmeticEnvironmentReadbackView.

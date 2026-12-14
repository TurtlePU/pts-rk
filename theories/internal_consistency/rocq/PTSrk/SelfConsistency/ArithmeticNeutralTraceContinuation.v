(** Recover the genuine predecessor count, use the strict-certificate
    induction hypothesis, and reassemble a lifted leading expansion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope ArithmeticReadbackCostViews ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSyntax
 ArithmeticNeutralTraceSetup ArithmeticNeutralTraceArithmetic ArithmeticNeutralTraceAssembly.
Module ArithmeticNeutralTraceContinuation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters
 ArithmeticNeutralTraceSyntax.ArithmeticNeutralTraceSyntax ArithmeticNeutralTraceSetup.ArithmeticNeutralTraceSetup
 ArithmeticNeutralTraceArithmetic.ArithmeticNeutralTraceArithmetic.
Definition continue G P D f s w c j (HS:derives G (conditions P)) (HP:derives G (before (property P) D))
 (HL:derives G (Le (Succ c) D)) (HB:derives G (budget_bound P j)) (HJ:derives G (count_bound P j))
 (HD:derives G (code_bound P c)) (HR:derives G (source P s c))
 (BN:derives G (envelope (exponent (seed P) (intermediate P)) (context_length P)))
 (BF:derives G (envelope (exponent (seed P) (intermediate P)) f))
 (BS:derives G (envelope (exponent (seed P) (intermediate P)) s))
 (BW:derives G (envelope (exponent (seed P) (intermediate P)) w))
 (HW:derives G (fact (normal_table P) (Succ (normal_bound P)) WeakTarget [context_length P;f;w;s]))
 (HC:derives G (count P (binary CConversion w c) j)) : derives G (output P f j).
Proof.
 pose proof (ArithmeticReadbackCostViews.expansion G (cost_bound P) (normal_table P) (Succ (normal_bound P)) (cost_table P) w c j (cost_model G P HS) HC) as HV.
 pose proof (renaming _ _ S HS) as PS;rewrite conditions_rename in PS.
 pose proof (renaming _ _ S HP) as PP;rewrite before_rename,property_rename in PP.
 pose proof (renaming _ _ S HL) as PL;cbn [rename_formula rename_term] in PL.
 pose proof (renaming _ _ S HB) as PB;rewrite budget_bound_rename in PB.
 pose proof (renaming _ _ S HJ) as PJ;rewrite count_bound_rename in PJ.
 pose proof (renaming _ _ S HD) as PD;rewrite code_bound_rename in PD.
 pose proof (renaming _ _ S HR) as PR;rewrite source_rename in PR.
 pose proof (renaming _ _ S BN) as PN;rewrite envelope_rename,exponent_rename in PN.
 pose proof (renaming _ _ S BF) as PF;rewrite envelope_rename,exponent_rename in PF.
 pose proof (renaming _ _ S BS) as PT;rewrite envelope_rename,exponent_rename in PT.
 pose proof (renaming _ _ S BW) as PW;rewrite envelope_rename,exponent_rename in PW.
 pose proof (renaming _ _ S HW) as PH;rewrite fact_rename in PH;cbn [map rename_term] in PH.
 eapply ex_elim;[exact HV|]. unfold shift_formula;rewrite output_rename.
 match goal with |-derives ?C _=>
 assert (EJ:derives C (Eq (Succ (Var 0)) (shift_term j))) by (eapply and_left;eapply and_right;apply here);
 assert (BI:derives C (Le (Var 0) (shift_term j))) by (eapply and_left;apply here);
 assert (BJ:derives C (Le (Succ (Var 0)) (shift_term j))) by (eapply right_equality;[exact EJ|apply reflexive])
 end.
 eapply output_index_equal;[exact EJ|].
 eapply ArithmeticNeutralTraceAssembly.expansion;
 [apply under;exact PS|eapply budget_pred;[exact BJ|apply under;exact PB]|eapply count_pred;[exact BJ|apply under;exact PJ]|
  apply under;exact PN|apply under;exact PF|apply under;exact PT|apply under;exact PW|apply under;exact PH|].
 eapply use_at;
 [eapply prior;[apply under;exact PP|apply under;exact PL]|eapply budget_pred;[exact BI|apply under;exact PB]|
  eapply count_pred;[exact BI|apply under;exact PJ]|apply under;exact PD|apply under;exact PR|
  eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticNeutralTraceContinuation.
Print Assumptions ArithmeticNeutralTraceContinuation.continue.

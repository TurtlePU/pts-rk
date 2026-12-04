(** Prepending one genuine weak step preserves the fixed trace envelope;
    only the certificate budget and exact expansion count increase. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceBudget
 ArithmeticReadbackCostProgram ArithmeticReadbackCostConstructors ArithmeticNeutralTraceOutput
 ArithmeticHeadTraceParameters ArithmeticHeadTraceSetup ArithmeticHeadTraceSyntax.
Module ArithmeticHeadTraceConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget.ArithmeticReadbackTraceBudget
 ArithmeticHeadTraceParameters.ArithmeticHeadTraceParameters ArithmeticHeadTraceSetup.ArithmeticHeadTraceSetup ArithmeticHeadTraceSyntax.ArithmeticHeadTraceSyntax.
Definition value G P n t w s q j d (HC:derives G (conditions P))
 (HW:derives G (fact (normal_table P) (Succ (normal_bound P)) WeakTarget [n;t;w;s]))
 (BT:derives G (Le t (seed P))) (BW:derives G (Le w (seed P)))
 (HQ:derives G (Le (Succ q) (seed P))) (HJ:derives G (Le (Succ j) (seed P)))
 (HD:derives G (envelope (exponent (seed P) q) d))
 (HT:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) true (exponent (seed P) (intermediate P)) n s d (final_target P)))
 (HK:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true d j)) :
 derives G (output P n t (Succ q) (Succ j)).
Proof.
 pose proof (ArithmeticHeadReadbackEnvelope.step G (seed P) q w d BW HD) as ED.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true (trace_bound P) (normal_table P) (Succ (normal_bound P)) (trace_table P)
  (exponent (seed P) (intermediate P)) n s d (final_target P) (trace_model G P HC) HT) as BR.
 assert (BG:derives G (ArithmeticReadbackTraceBounds.bounds (exponent (seed P) (intermediate P)) n t (final_target P))).
 { apply and_intro;[eapply and_left;exact BR|apply and_intro;[apply input;exact BT|eapply and_right;eapply and_right;exact BR]]. }
 eapply ArithmeticNeutralTraceOutput.introduce;[exact ED| |].
 - eapply ArithmeticReadbackTraceConstructors.expansion;
   [exact (trace_model G P HC)|exact HW|exact HT|apply input;exact BT|apply input;exact BW|].
   exact (trace_head G (seed P) true (intermediate P) (Succ q) (trace_bound P) n t (binary CConversion w d) (final_target P)
     (intermediate_size G P HC) HQ (trace_capacity G P HC) BG ED).
 - eapply ArithmeticReadbackCostConstructors.expansion;[exact (cost_model G P HC)|exact HK|].
   exact (cost_head G (seed P) true (cost_bound P) (binary CConversion w d) (Succ j)
     (cost_capacity G P HC) (certificate_bound G (seed P) (Succ q) _ HQ ED) HJ).
Defined.
Definition step G P n t w s q j (HC:derives G (conditions P))
 (HW:derives G (fact (normal_table P) (Succ (normal_bound P)) WeakTarget [n;t;w;s]))
 (BT:derives G (Le t (seed P))) (BW:derives G (Le w (seed P)))
 (HQ:derives G (Le (Succ q) (seed P))) (HJ:derives G (Le (Succ j) (seed P)))
 (HR:derives G (output P n s q j)) : derives G (output P n t (Succ q) (Succ j)).
Proof.
 pose proof (renaming _ _ S HC) as PC;rewrite conditions_rename in PC.
 pose proof (renaming _ _ S HW) as PW;rewrite fact_rename in PW;cbn [map rename_term] in PW.
 pose proof (renaming _ _ S BT) as PT;cbn [rename_formula] in PT.
 pose proof (renaming _ _ S BW) as PWbound;cbn [rename_formula] in PWbound.
 pose proof (renaming _ _ S HQ) as PQ;cbn [rename_formula rename_term] in PQ.
 pose proof (renaming _ _ S HJ) as PJ;cbn [rename_formula rename_term] in PJ.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite output_rename;cbn [rename_term].
 eapply value;
 [apply under;exact PC|apply under;exact PW|apply under;exact PT|apply under;exact PWbound|apply under;exact PQ|apply under;exact PJ|
  eapply and_left;eapply and_right;apply here|
  eapply and_left;eapply and_right;eapply and_right;apply here|
  eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
Definition budget_equal G P n t q p j (HE:derives G (Eq q p)) (HR:derives G (output P n t q j)) : derives G (output P n t p j).
Proof. exact (ArithmeticNeutralTraceOutput.budget_equal G (seed P) (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) (intermediate P) n t q p j (final_target P) HE HR). Defined.
Definition count_equal G P n t q j k (HE:derives G (Eq j k)) (HR:derives G (output P n t q j)) : derives G (output P n t q k).
Proof. exact (ArithmeticNeutralTraceOutput.count_equal G (seed P) (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) (intermediate P) n t q j k (final_target P) HE HR). Defined.
Definition source_equal G P n t s q j (HE:derives G (Eq t s)) (HR:derives G (output P n t q j)) : derives G (output P n s q j).
Proof. exact (ArithmeticNeutralTraceOutput.source_equal G (seed P) (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) (intermediate P) n t s q j (final_target P) HE HR). Defined.
End ArithmeticHeadTraceConstruction.
Print Assumptions ArithmeticHeadTraceConstruction.value.
Print Assumptions ArithmeticHeadTraceConstruction.step.

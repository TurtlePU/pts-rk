(** The previously proved quantitative neutral theorem instantiated at the
    fixed structural-readback models. Its scope and non-lambda guards remain literal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticPairEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticNeutralTraceParameters ArithmeticNeutralTraceSetup ArithmeticNeutralTrace
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.
Module ArithmeticStandardTraceNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition parameters P i q n b db x y k:=ArithmeticNeutralTraceParameters.NeutralTraceParameters
 (seed P) i q (trace_bound P) (trace_table P) (normal_bound P) (target_syntax_table P) (Succ (target_syntax_bound P)) (normal_table P)
 (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) n b db y x k.
Definition value G P i q n a b da db x y j k (HC:derives G (conditions P))
 (HI:derives G (Le i q)) (HQ:derives G (Le (Succ (Add q j)) (seed P))) (HJ:derives G (Le (Add j k) (seed P)))
 (HS:derives G (fact (target_syntax_table P) (Succ (target_syntax_bound P)) Scope [n;b]))
 (HL:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda x)))
 (HA:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) true (exponent (seed P) i) n a da x))
 (HB:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) true (exponent (seed P) i) n b db y))
 (EA:derives G (envelope (exponent (seed P) q) da)) (EB:derives G (envelope (exponent (seed P) q) db))
 (CA:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true da j))
 (CB:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true db k)) :
 derives G (prepared P (Succ i) n (binary TApp a b) (Succ (Add q j)) (Add j k) (binary TApp x y)).
Proof.
 eapply (ArithmeticNeutralTrace.neutral_application _ (parameters P i q n b db x y k));
 [|exact HQ|exact HJ|exact EA|exact HA|exact CA].
 unfold ArithmeticNeutralTraceSetup.conditions.
 repeat first [exact (normal_model G P HC)|exact (trace_model G P HC)|exact (cost_model G P HC)|
  exact (normal_capacity G P HC)|exact (trace_capacity G P HC)|exact (cost_capacity G P HC)|
  exact HI|exact HB|exact EB|exact CB|exact HS|exact HL|apply eq_reflexivity|apply and_intro].
Defined.
End ArithmeticStandardTraceNeutral.
Print Assumptions ArithmeticStandardTraceNeutral.value.

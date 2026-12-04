(** Internal integration of original and enlarged finite models. The counted
    path carrier is unchanged when its external normal model is enlarged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity
 ArithmeticHeadPathProgram ArithmeticHeadReadbackEnvelope ArithmeticReadbackScopeBounds ArithmeticAuxiliaryScope ArithmeticStandardScopes
 ArithmeticHeadTraceParameters ArithmeticHeadTraceSetup ArithmeticHeadTrace ArithmeticNeutralTraceOutput ArithmeticTraceOutputTransport
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.
Module ArithmeticStandardTraceModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition syntax_increase G P (HC:derives G (conditions P)) : derives G (Le (syntax_bound P) (target_syntax_bound P)).
Proof. exact (ArithmeticReadbackScopeBounds.source_capacity G (syntax_bound P) (source_normal_bound P) (target_syntax_bound P) (scope_capacity G P HC)). Defined.
Definition normal_increase G P (HC:derives G (conditions P)) : derives G (Le (source_normal_bound P) (normal_bound P)).
Proof. eapply transitive;[exact (normal_size G P HC)|eapply transitive;[apply cover|exact (normal_capacity G P HC)]]. Defined.
Definition normal_included G P (HC:derives G (conditions P)) :
 derives G (included (source_normal_table P) (normal_table P) (Succ (source_normal_bound P))).
Proof.
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (normal_increase G P HC)|apply successor_monotone;exact (syntax_increase G P HC)|
  exact (ArithmeticModelCarrier.original_included G (syntax_bound P) (target_syntax_bound P) (syntax_table P) (target_syntax_table P)
    (syntax_increase G P HC) (syntax_model G P HC) (target_syntax_model G P HC))|
  exact (source_normal_model G P HC)|exact (normal_model G P HC)].
Defined.
Definition normal_export G P op xs (HC:derives G (conditions P))
 (HF:derives G (ArithmeticNormalizedFacts.fact (source_normal_table P) (Succ (source_normal_bound P)) op xs)) :
 derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) op xs).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G (source_normal_bound P) (normal_bound P) (syntax_bound P) (target_syntax_bound P)
 (syntax_table P) (target_syntax_table P) (source_normal_table P) (normal_table P) op xs (normal_increase G P HC) (syntax_increase G P HC)
 (syntax_model G P HC) (target_syntax_model G P HC) (source_normal_model G P HC) (normal_model G P HC) HF). Defined.
Definition path_export G P n t h u (HC:derives G (conditions P))
 (HF:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t h u)) :
 derives G (ArithmeticHeadPathProgram.fact (path_bound P) (lifted_path_table P) n t h u).
Proof.
 apply and_intro;[eapply and_left;exact HF|].
 eapply use_included;
 [eapply ArithmeticRelativeModelCarrier.included_models;
  [apply reflexive|apply successor_monotone;exact (normal_increase G P HC)|exact (normal_included G P HC)|
   exact (path_model G P HC)|exact (lifted_path_model G P HC)]|
  eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition head_parameters P i v:=ArithmeticHeadTraceParameters.HeadTraceParameters
 (seed P) i (path_bound P) (lifted_path_table P) (normal_bound P) (normal_table P)
 (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) v.
Definition head_conditions G P i v (HC:derives G (conditions P)) (HI:derives G (Le i (seed P))) :
 derives G (ArithmeticHeadTraceSetup.conditions (head_parameters P i v)).
Proof.
 unfold ArithmeticHeadTraceSetup.conditions.
 repeat first [exact (lifted_path_model G P HC)|exact (trace_model G P HC)|exact (cost_model G P HC)|
  exact (trace_capacity G P HC)|exact (cost_capacity G P HC)|exact (path_size G P HC)|exact HI|apply eq_reflexivity|apply and_intro].
Defined.
Definition prepend G P i n t h u q j v (HC:derives G (conditions P)) (HI:derives G (Le i (seed P)))
 (HF:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t h u))
 (HQ:derives G (Le (Add h q) (seed P))) (HJ:derives G (Le (Add h j) (seed P)))
 (HR:derives G (prepared P i n u q j v)) : derives G (prepared P i n t (Add h q) (Add h j) v).
Proof. exact (ArithmeticHeadTrace.prepend G (head_parameters P i v) h n t u q j (head_conditions G P i v HC HI)
 (path_export G P n t h u HC HF) HQ HJ HR). Defined.
Definition target_scope G P n u (HC:derives G (conditions P)) (HF:derives G (normal P n u)) :
 derives G (fact (target_syntax_table P) (Succ (target_syntax_bound P)) Scope [n;u]).
Proof.
 eapply (ArithmeticAuxiliaryScope.normal_scope _ true);
 [exact (syntax_increase G P HC)|exact (syntax_model G P HC)|exact (target_syntax_model G P HC)|exact (source_normal_model G P HC)|exact HF|].
 eapply ArithmeticReadbackScopeBounds.field_head;[exact (scope_capacity G P HC)| |];apply reflects;
 [exact (field_bound G (source_normal_table P) (Succ (source_normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;u] 0 HF)|
  exact (field_bound G (source_normal_table P) (Succ (source_normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;u] 1 HF)].
Defined.
Definition source_scope G P n t j u (HC:derives G (conditions P)) (HF:derives G (source P n t j u))
 (HN:derives G (normal P n u)) : derives G (fact (target_syntax_table P) (Succ (target_syntax_bound P)) Scope [n;t]).
Proof. exact (ArithmeticStandardScopes.source_scope G (standard_bound P) (standard_table P) (path_bound P) (path_table P)
 (source_normal_bound P) (source_normal_table P) (syntax_bound P) (syntax_table P) (target_syntax_bound P) (target_syntax_table P) u n t j
 (syntax_model G P HC) (target_syntax_model G P HC) (source_normal_model G P HC) (path_model G P HC) (standard_model G P HC)
 (scope_capacity G P HC) (path_scope_capacity G P HC) HF (target_scope G P n u HC HN)). Defined.
Definition source_field G P n t j u k (HC:derives G (conditions P)) (HF:derives G (source P n t j u)) :
 derives G (Le (nth k [n;t;j;u] Zero) (seed P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (standard_table P) (Succ (standard_bound P)) Context [n;t;j;u] k HF)|exact (standard_size G P HC)]. Defined.
End ArithmeticStandardTraceModels.
Print Assumptions ArithmeticStandardTraceModels.prepend.
Print Assumptions ArithmeticStandardTraceModels.source_scope.

(** Literal normal-target inversion supplies both normal children and the
    non-lambda function guard needed by quantitative neutral application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticTypedEnvironmentSyntax
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.
Module ArithmeticStandardTraceViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters
 ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition atomic_nonlambda G V R m T n t (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (HF:derives G (fact T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.AtomicNormal) [n;t])) :
 derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda t)).
Proof.
 apply imp_intro.
 match goal with |-derives ?C _=>
 pose proof (push 2 t C _ (under _ _ _ HM)) as PM;
 pose proof (push 2 t C _ (under _ _ _ HF)) as PF end.
 unfold raise in PM,PF;rewrite ArithmeticNormalizedFacts.model_rename in PM;rewrite fact_rename in PF.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
 eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact PM|].
 eapply transport;[|apply under;exact PF].
 split;[apply eq_reflexivity|split;[apply here|exact tt]].
Defined.
Definition child_views q P n x y:=And (normal P n x)
 (And (normal P (next q n) y) (match q with AppNode=>Not (ArithmeticTypedEnvironmentSyntax.lambda x)|_=>Eq Zero Zero end)).
Definition children G q P n x y (HC:derives G (conditions P)) (HF:derives G (normal P n (binary (tag q) x y))) :
 derives G (child_views q P n x y).
Proof.
 destruct q.
 - pose proof (ArithmeticNormalAtomicView.normal_atomic G TPi (source_normal_bound P) (syntax_table P) (Succ (syntax_bound P))
    (source_normal_table P) (Succ (source_normal_bound P)) n _ ltac:(discriminate) (source_normal_model G P HC) HF) as HA.
   pose proof (ArithmeticNormalViews.node_children G PiNode (source_normal_bound P) (syntax_table P) (Succ (syntax_bound P))
    (source_normal_table P) (Succ (source_normal_bound P)) n x y (source_normal_model G P HC) HA) as CH.
   apply and_intro;[eapply and_left;exact CH|apply and_intro;[eapply and_right;exact CH|apply eq_reflexivity]].
 - pose proof (ArithmeticNormalViews.node_children G LamNode (source_normal_bound P) (syntax_table P) (Succ (syntax_bound P))
    (source_normal_table P) (Succ (source_normal_bound P)) n x y (source_normal_model G P HC) HF) as CH.
   apply and_intro;[eapply and_left;exact CH|apply and_intro;[eapply and_right;exact CH|apply eq_reflexivity]].
 - pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp (source_normal_bound P) (syntax_table P) (Succ (syntax_bound P))
    (source_normal_table P) (Succ (source_normal_bound P)) n _ ltac:(discriminate) (source_normal_model G P HC) HF) as HA.
   pose proof (ArithmeticNormalViews.node_children G AppNode (source_normal_bound P) (syntax_table P) (Succ (syntax_bound P))
    (source_normal_table P) (Succ (source_normal_bound P)) n x y (source_normal_model G P HC) HA) as CH.
   apply and_intro.
   + eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact (source_normal_model G P HC)|eapply and_left;exact CH].
   + apply and_intro;[eapply and_right;exact CH|].
     eapply atomic_nonlambda;[exact (source_normal_model G P HC)|eapply and_left;exact CH].
Defined.
End ArithmeticStandardTraceViews.
Print Assumptions ArithmeticStandardTraceViews.atomic_nonlambda.
Print Assumptions ArithmeticStandardTraceViews.children.

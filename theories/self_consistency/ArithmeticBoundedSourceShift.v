(** Recover any observed source Shift using only its input field bound.
    The observation model and context-scope helpers do not enter the result
    bound. Original Shift functionality is not needed: recover that witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairSquaring ArithmeticShiftPolynomial ArithmeticShiftHeadRecovery
 ArithmeticScopePolynomialRecovery ArithmeticPolynomialWorkerScope ArithmeticPolynomialShiftSyntax
 ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerOperations ArithmeticTypedEnvironmentSyntax.
Module ArithmeticBoundedSourceShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup
 ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Definition source_scope_bound G W (MW:derives G (conditions W)) : derives G (Le (source_size W) (scope_bound W)).
Proof.
 eapply transitive;[exact (call_field G Scope [source_size W;source_size W] 0)|].
 exact (ArithmeticScopePolynomialRecovery.data_cover G _ _ (source_scope_cover G W MW)).
Defined.
Definition recover G W B R k t u (MW:derives G (conditions W))
 (MR:derives G (model B R (Succ B)))
 (BK:derives G (Le k (source_size W))) (BT:derives G (Le t (source_size W)))
 (HS:derives G (fact R (Succ B) Shift [k;t;u])) :
 derives G (And (Le u (range_bound W)) (shifted W k t u)).
Proof.
 pose proof (ArithmeticShiftPolynomial.bound G B R t k u MR HS) as BU.
 pose proof (transitive _ _ _ _ BU (ArithmeticPairSquaring.monotone G _ _ BT)) as BC.
 apply and_intro.
 - eapply transitive;[exact BC|];eapply transitive;
   [apply ArithmeticPairSquaring.monotone;exact (source_scope_bound G W MW)|exact (output_cover G W MW)].
 - eapply ArithmeticShiftHeadRecovery.recover;
   [exact MR|exact (ArithmeticHereditaryNaturalitySetup.completion_model G _ (transport_conditions G W MW))|
    eapply transitive;[exact (beta_shift_cover G W MW)|exact (ArithmeticBoundedWorkerOperations.completion_include G W MW)]|
    exact HS|].
   eapply transitive;[|unfold ArithmeticPolynomialShiftSyntax.query;apply extend_right].
   apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BK|apply pair_monotone;[exact BT|apply pair_monotone;[exact BC|apply reflexive]]]].
Defined.
Definition replacement G W B R r n E t v u
 (MW:derives G (conditions W)) (MR:derives G (model B R (Succ B)))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced (source W) r n E t v))
 (HS:derives G (fact R (Succ B) Shift [Zero;t;u])) :
 derives G (And (Le u (range_bound W)) (shifted W Zero t u)).
Proof.
 eapply recover;[exact MW|exact MR|apply zero| |exact HS].
 exact (ArithmeticBoundedWorkerOperations.source_field G W ArithmeticHereditaryProgram.Replace [r;n;E;t;v] 3 HW).
Defined.
End ArithmeticBoundedSourceShift.
Print Assumptions ArithmeticBoundedSourceShift.recover.
Print Assumptions ArithmeticBoundedSourceShift.replacement.

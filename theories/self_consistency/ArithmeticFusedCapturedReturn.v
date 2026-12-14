(** A captured call returns literal target typing/classification and retains
    its ORIGINAL lambda closure, without fresh model witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedCall
 ArithmeticFusedCapturedBody ArithmeticFusedRetainedClosure ArithmeticFusedClosureEnvironment.
Module ArithmeticFusedCapturedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition inputs O S0 s v k C Env t B b bv r:=And (ArithmeticFusedCapturedBody.inputs O S0 s v k C Env t B b)
 (And (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Natural [b;bv]) (Le bv r)).
Definition result O S0 s v k C Env t B b r:=ArithmeticFusedRetainedClosure.result O
 (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s) S0 (ArithmeticFusedCapturedPrefix.target s v)
 (bound s) k (ArithmeticFusedCapturedNumerics.width O s) k C (depth v) (context v) Env t B b r.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition retained_inputs G O S0 s v k C Env t B b bv r
 (IN:derives G (inputs O S0 s v k C Env t B b bv r)):
 derives G (ArithmeticFusedRetainedClosure.inputs O (ArithmeticWorkerConstructionSetup.source (worker s))
 (interpretation s) S0 (ArithmeticFusedCapturedPrefix.target s v) (bound s) k k C (depth v) (context v) Env t B b bv r).
Proof.
 pose proof (and_left _ _ _ IN) as BODY;pose proof (and_left _ _ _ BODY) as CALL.
 assert (ST:derives G (start s v)) by (field CALL).
 pose proof (and_left _ _ _ ST) as CH.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH))) as II.
 pose proof (and_left _ _ _ II) as MQ0.
 pose proof (and_left _ _ _ (and_right _ _ _ II)) as MJ.
 assert (BOUND:derives G (Le (syntax_bound O) (syntax_bound (interpretation s)))).
 { eapply transitive;[apply ArithmeticFusedCapturedNumerics.syntax_old|].
   eapply transitive;[exact (ArithmeticFusedCapturedPrefix.source_small G O s ltac:(field CALL))|].
   exact (ArithmeticTypingOffsetModels.source_target_bound G _ MQ0). }
 unfold ArithmeticFusedRetainedClosure.inputs;do 9 (apply and_intro;
 [first [exact MJ|exact BOUND|exact (ArithmeticFusedCapturedNumerics.worker_conditions G s v ST)|field CALL|field BODY|field IN]|]);field IN.
Defined.
Definition total G O S0 s v k C Env t B b bv r
 (IN:derives G (inputs O S0 s v k C Env t B b bv r)):
 derives G (result O S0 s v k C Env t B b r).
Proof.
 exact (ArithmeticFusedRetainedClosure.build G O (ArithmeticWorkerConstructionSetup.source (worker s))
 (interpretation s) S0 (ArithmeticFusedCapturedPrefix.target s v) (bound s) k (ArithmeticFusedCapturedNumerics.width O s)
 k C (depth v) (context v) Env t B b bv r (retained_inputs G O S0 s v k C Env t B b bv r IN)
 (ArithmeticFusedCapturedBody.sorted _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ IN))).
Defined.
End ArithmeticFusedCapturedReturn.
Print Assumptions ArithmeticFusedCapturedReturn.total.

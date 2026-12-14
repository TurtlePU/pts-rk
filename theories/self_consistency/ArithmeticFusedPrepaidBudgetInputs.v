(** The argument atom and product price are computed at the same insertion
    table as the two original strict operand results. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureWindow
 ArithmeticFusedFutureFamilyContext ArithmeticFusedApplicationRange ArithmeticFusedPrepaidBudgetNamed
 ArithmeticFusedPrepaidBudgetWindow ArithmeticFusedMemoryPremise ArithmeticFusedMemoryResult
 ArithmeticFusedGradedFunding ArithmeticFusedGradedCaptureBody ArithmeticFusedCapturedNumerics
 ArithmeticFusedComputedArgument ArithmeticFusedRankOneReplaySyntax ArithmeticFusedEnvironmentWidth
 ArithmeticBinaryConstructors ArithmeticFusedMemoryActivation ArithmeticFusedBinderAssembly ArithmeticFusedFutureFamilyBinder
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceProductTyping.
Module ArithmeticFusedPrepaidBudgetInputs.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module W:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Module P:=ArithmeticFusedMemoryPremise.ArithmeticFusedMemoryPremise.
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary StructuralCodes.TPi).
Local Abbreviation rr s v a x:=(replaced (K s) (Succ Zero) (depth v) (env v) a x).
Local Abbreviation ty s v t T:=(typing (classifier s) (arity v) (domain v) t T).
Local Abbreviation sort0 s v X:=(classified (interpretation s) Zero (depth v) (context v) X).
Local Abbreviation cap:=ArithmeticFusedApplicationRange.capacity.
Local Abbreviation sel O s v e g f B arg T I:=(P.selected O s v e (seed s) g f B arg T I).
Definition inputs O s v e g f B arg T I fn X Y u:=
 let nv:=W.narrow v e I in
 And (sel O s v e g f B arg T I)
 (And (ArithmeticFusedComputedArgument.atom (local s nv) u X)
 (And (Le (pi X Y) (ArithmeticFusedRankOneReplaySyntax.sibling (bound s)))
 (ArithmeticFusedMemoryResult.point O (source s) (tick nv) (local s nv) (ArithmeticFusedFutureGuardedFrame.worlds s nv)
  (seed s) g f B fn (pi X Y)))).
Definition selected G O s v w Z e g f B arg T I fn X Y u (ready:C.ready G s v w Z)
 (within:derives G (Le e (remaining v))) (index:derives G (Le I (cap s)))
 (pair:derives G (sel O s v e g f B arg T I)) (ft:derives G (ty s v f B)) (at0:derives G (ty s v arg T))
 (sf:derives G (rr s v f fn)) (tf:derives G (rr s v B (pi X Y)))
 (sa:derives G (rr s v arg u)) (ta:derives G (rr s v T X)) (cl:derives G (sort0 s v X)):
 derives G (inputs O s v e g f B arg T I fn X Y u).
Proof.
 pose (nv:=W.narrow v e I).
 pose (nr:=ArithmeticFusedPrepaidBudgetWindow.ready G s v w Z e I ready within index (and_left _ _ _ pair)).
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions G s v (C.facts ready C.Started)) as model.
 pose proof (ArithmeticFusedPrepaidBudgetNamed.named G O (source s) (tick nv) (local s nv)
  (ArithmeticFusedFutureGuardedFrame.worlds s nv) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) g f B fn (pi X Y)
  model sf tf (and_left _ _ _ (and_right _ _ _ pair))) as function.
 pose proof (ArithmeticFusedPrepaidBudgetNamed.named G O (source s) (tick nv) (local s nv)
  (ArithmeticFusedFutureGuardedFrame.worlds s nv) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) g arg T u X
  model sa ta (and_right _ _ _ (and_right _ _ _ pair))) as operand.
 apply and_intro;[exact pair|apply and_intro;[|apply and_intro;[|exact function]]].
 - eapply (ArithmeticFusedGradedCaptureBody.argument G s nv w _ g nr arg T u X);
   [exact at0|eapply and_left;exact operand|exact cl].
 - eapply (ArithmeticFusedGradedCaptureBody.classifier_price G s nv w _ g nr f B fn X Y);
   [exact ft|eapply and_left;exact function].
Defined.
Definition product G O s v w Z e g f Dom Cod arg I fn X Y u a av b bv VX
 (ready:C.ready G s v w Z) (within:derives G (Le e (remaining v))) (index:derives G (Le I (cap s)))
 (pair:derives G (sel O s v e g f (pi Dom Cod) arg Dom I))
 (ft:derives G (ty s v f (pi Dom Cod))) (at0:derives G (ty s v arg Dom))
 (sf:derives G (rr s v f fn)) (tf:derives G (rr s v (pi Dom Cod) (pi X Y)))
 (sa:derives G (rr s v arg u)) (tx:derives G (rr s v Dom X))
 (head:derives G (lambda fn))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (ArithmeticCheckerProgram.binary StructuralCodes.TApp f arg)))
 (na:derives G (ArithmeticHereditaryNormalSyntax.normal (classifier s) (arity v) Dom))
 (dom:derives G (ArithmeticFusedBinderAssembly.point (classifier s) (interpretation s) (Succ Zero)
  (arity v) (domain v) (depth v) (context v) (env v) Dom (ArithmeticCheckerProgram.unary StructuralCodes.TSort a) X VX))
 (da:derives G (ty s v Dom (ArithmeticCheckerProgram.unary StructuralCodes.TSort a)))
 (db:derives G (typing (classifier s) (Succ (arity v)) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend (domain v) Dom)
  Cod (ArithmeticCheckerProgram.unary StructuralCodes.TSort b)))
 (ga:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) a av))
 (gb:derives G (ArithmeticFusedBinderAssembly.grade (classifier s) b bv)):
 derives G (inputs O s v e g f (pi Dom Cod) arg Dom I fn X Y u).
Proof.
 pose (nv:=W.narrow v e I).
 pose (nr:=ArithmeticFusedPrepaidBudgetWindow.ready G s v w Z e I ready within index (and_left _ _ _ pair)).
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions G s v (C.facts ready C.Started)) as model.
 pose proof (ArithmeticFusedPrepaidBudgetNamed.named G O (source s) (tick nv) (local s nv)
  (ArithmeticFusedFutureGuardedFrame.worlds s nv) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) g f (pi Dom Cod) fn (pi X Y)
  model sf tf (and_left _ _ _ (and_right _ _ _ pair))) as function.
 pose proof (ArithmeticFusedMemoryActivation.source_ranks G O s nv w _ nr (seed s) g f Dom Cod fn (pi X Y) arg a av b bv
   function nf head na da db ga gb) as ranks.
 eapply selected;[exact ready|exact within|exact index|exact pair|exact ft|exact at0|exact sf|exact tf|exact sa|exact tx|].
 exact (ArithmeticFusedMemoryActivation.domain_zero G s nv w _ nr Dom a av bv X VX dom ga ranks).
Defined.
End ArithmeticFusedPrepaidBudgetInputs.
Print Assumptions ArithmeticFusedPrepaidBudgetInputs.selected.
Print Assumptions ArithmeticFusedPrepaidBudgetInputs.product.

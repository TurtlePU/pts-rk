(** A strict computed head may itself be an application. Its retained slot-aware
    origin supplies the original body that validates the enclosing beta return. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureComputedEntry ArithmeticFusedZeroSelection ArithmeticOffsetIdentityBudget ArithmeticFusedPrepaidBudgetScale
 ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding ArithmeticFusedBinderAssembly ArithmeticFusedCapturedNumerics ArithmeticFusedEnvironmentWidth
 ArithmeticWorkerConstructionSetup ArithmeticFusedIndexedMemoryResult ArithmeticFusedIndexedNestedStrict ArithmeticFusedIndexedNestedRequest
 ArithmeticFusedIndexedNestedEndpoint ArithmeticFusedIndexedNestedObserve.
Module ArithmeticFusedIndexedNestedApplication.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module A:=ArithmeticFusedIndexedNestedRequest.ArithmeticFusedIndexedNestedRequest.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module S:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp). Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation rr s v t x:=(replaced (ArithmeticWorkerConstructionSetup.source (worker s)) (Succ Zero) (depth v) (env v) t x).
Local Abbreviation grade0:=ArithmeticFusedBinderAssembly.grade. Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation strict O s v p t A0:=(ArithmeticFusedIndexedMemoryResult.result O (source s) (tick v) (local s v)
 (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) (S.absolute O (Succ (A.grade p))) t A0).
Definition contracted G O s v p w Z a av b bv
 (ready:C.ready G s v w Z) (model:derives G (conditions O)) (old_width:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (identity_room:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (paid:derives G (Le (Add (S.stride O) (A.horizon p)) (remaining v))) (carried:derives G (Le (A.grade p) (ArithmeticFusedCapturedNumerics.carrier s)))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) (seed s) (S.absolute O (A.grade p)) (depth v) (context v)))
 (at_next:derives G (start s (A.next v p)))
 (old:derives G (typing (origin s) (arity v) (domain v) (A.function p) (pi (A.domain0 p) (A.codomain p))))
 (arg_old:derives G (typing (origin s) (arity v) (domain v) (A.argument p) (A.domain0 p)))
 (dom_old:derives G (typing (origin s) (arity v) (domain v) (A.domain0 p) (sort a)))
 (cod_old:derives G (typing (origin s) (Succ (arity v)) (ext (domain v) (A.domain0 p)) (A.codomain p) (sort b)))
 (ga:derives G (grade0 (origin s) a av)) (gb:derives G (grade0 (origin s) b bv))
 (normal:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app (A.function p) (A.argument p))))
 (sf:derives G (rr s v (A.function p) (lam (A.annot p) (A.body p))))
 (tf:derives G (rr s v (pi (A.domain0 p) (A.codomain p)) (pi (A.domtype p) (A.codtype p))))
 (sa:derives G (rr s v (A.argument p) (A.value0 p))) (tx:derives G (rr s v (A.domain0 p) (A.domtype p)))
 (frow:derives G (strict O s v p (A.function p) (pi (A.domain0 p) (A.codomain p))))
 (arow:derives G (strict O s v p (A.argument p) (A.domain0 p)))
 (drow:derives G (strict O s v p (A.domain0 p) (sort a)))
 (product:derives G (classified (interpretation s) (A.rank0 p) (depth v) (context v) (pi (A.domtype p) (A.codtype p))))
 (parent:derives G (ArithmeticFusedFutureComputedEntry.joined (local s (A.next v p)) (app (A.function p) (A.argument p)) (A.classifier p) (A.result0 p) (A.type0 p)))
:derives G (A.output O s v p).
Proof.
 eapply (ArithmeticFusedIndexedNestedStrict.from_strict G O s v w Z (seed s) (S.absolute O (Succ (A.grade p)))
  (A.function p)(A.argument p)(A.domain0 p)(A.codomain p) a av b bv (lam (A.annot p)(A.body p))(A.domtype p)(A.codtype p)(A.value0 p)
  ready model old_width identity_room);try eassumption.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid].
 - apply ArithmeticTypedEnvironment.lambda_intro.
 - intros call arg fn memory. eapply (ArithmeticFusedIndexedNestedObserve.computed G O s v p w Z ready call);[|exact memory].
   unfold A.req;apply and_intro;[exact carried|apply and_intro].
   + eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive|exact paid].
   + apply and_intro;[exact root|apply and_intro;[exact at_next|apply and_intro;[exact fn|]]].
     apply and_intro;[exact arg|apply and_intro;[exact product|exact parent]].
Defined.
End ArithmeticFusedIndexedNestedApplication.
Print Assumptions ArithmeticFusedIndexedNestedApplication.contracted.

(** Reconstruct the enclosing application from the named physical worker
    rows and the separately funded return of its stored lambda body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedRankDescent ArithmeticTypedReplacementSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureWindow
 ArithmeticFusedFutureComputedEntry ArithmeticFusedPrepaidBudgetRule ArithmeticFusedPrepaidBudgetScale ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureTypingDepth ArithmeticFusedMemoryActivation ArithmeticFusedMemoryCall ArithmeticFusedGradedLookup
 ArithmeticFusedBinderAssembly ArithmeticFusedFramedPaid ArithmeticFusedFramedFunding ArithmeticFusedApplicationRange ArithmeticFusedCapturedNumerics
 ArithmeticFusedIndexedNestedClassifier ArithmeticFusedIndexedNestedClassifierPhysical ArithmeticFusedIndexedApplicationRead ArithmeticFusedIndexedNestedBody
 ArithmeticFusedResidualResult ArithmeticFusedIndexedNestedTotal ArithmeticFusedIndexedNestedRequest ArithmeticFusedIndexedNestedEndpoint ArithmeticFusedIndexedNestedJoin
 ArithmeticFusedOuterContractedJoint ArithmeticFusedPrepaidRows ArithmeticFusedFutureGuardedCompletion ArithmeticFusedCapturedPrefix
 ArithmeticWorkerConstructionSetup ArithmeticWorkerBodyParallelResetGrade ArithmeticTypingRowDescent ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters.
Module ArithmeticFusedOuterContractedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module A:=ArithmeticFusedIndexedNestedRequest.ArithmeticFusedIndexedNestedRequest.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module End0:=ArithmeticFusedIndexedNestedEndpoint.ArithmeticFusedIndexedNestedEndpoint.
Module Scale:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module R:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort). Local Abbreviation one:=(Succ Zero).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation low s v t x:=(replaced (K s) one (depth v) (env v) t x).
Local Abbreviation wr:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed. Local Abbreviation L:=Scale.absolute.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition class_source G s v w z f u D B A a av b bv F V (r:C.ready G s v w z)
 (old:derives G (typing (origin s) (arity v) (domain v) f (pi D B)))
 (dom:derives G (typing (origin s) (arity v) (domain v) D (sort a)))
 (cod:derives G (typing (origin s) (Succ (arity v)) (ext (domain v) D) B (sort b)))
 (cls:derives G (typing (origin s) (arity v) (domain v) A (sort b)))
 (ga:derives G (grd (origin s) a av)) (gb:derives G (grd (origin s) b bv))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f u)))
 (head:derives G (joint (local s v) f (pi D B) F V)) (shape:derives G (lambda F)):
 derives G (classified (classifier s) one (arity v) (domain v) A).
Proof.
 pose (st:=C.facts r C.Started). pose (mo:=C.facts r C.OriginModel).
 pose (npi:=ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo st old).
 pose (nd:=and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false (arity v) D B st npi)).
 pose (bt:=ArithmeticFusedPrepaidBudgetRule.number G s v w z b bv r gb).
 assert (prod:derives G (classified (classifier s) one (arity v) (domain v) (pi D B))).
 { eapply imp_elim;[eapply imp_elim;[field (and_left _ _ _ head)|exact (ArithmeticFusedMemoryActivation.nonliteral G s v f u st nf)]|exact shape]. }
 assert (ranks:=ArithmeticTypedRankDescent.classified_bounds G (classifier s) one (arity v) (domain v) D B a av b bv
  (ltac:(field st)) (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st nd)
  (ArithmeticFusedPrepaidBudgetRule.typed G s v w z _ _ _ _ r dom)
  (ArithmeticFusedPrepaidBudgetRule.typed G s v w z _ _ _ _ r cod)
  (ArithmeticFusedPrepaidBudgetRule.number G s v w z a av r ga) bt prod).
 exact (ArithmeticTypedEnvironment.class_intro G (classifier s) one (arity v) (domain v) A b bv bt
  (and_right _ _ _ ranks) (ArithmeticFusedPrepaidBudgetRule.typed G s v w z _ _ _ _ r cls)).
Defined.

Definition data O s v p:=And (Le (A.grade p) (ArithmeticFusedCapturedNumerics.carrier s))
 (And (Le (Add (ArithmeticTypingRowDescent.carrier O) (A.horizon p)) (remaining v))
 (And (ArithmeticFusedGradedLookup.state (target s) (seed0 s) (L O (A.grade p)) (depth v)(context v))
 (And (start s (A.next v p))
 (And (joint (local s v) (A.function p) (pi (A.domain0 p) (A.codomain p)) (lam (A.annot p) (A.body p)) (pi (A.domtype p) (A.codtype p)))
 (And (A.operand O s v p)
 (And (classified (interpretation s) (A.rank0 p) (depth v) (context v) (pi (A.domtype p) (A.codtype p)))
 (And (classified (classifier s) one (arity v) (domain v) (A.classifier p))
 (And (low s v (app (A.function p) (A.argument p)) (A.result0 p))
 (And (low s v (A.classifier p) (A.type0 p))
 (ArithmeticFusedIndexedApplicationRead.computed (target s) (depth v) (A.value0 p) (A.codtype p) (A.type0 p))))))))))).
Lemma data_ren O s v p i:rename_formula i (data O s v p)=data (rename_parameters i O)(move_setup i s)(move_frame i v)(A.map (rename_term i) p).
Proof.
 unfold data,A.operand,A.next;cbn [rename_formula].
 rewrite ArithmeticFusedCapturedNumerics.carrier_ren,ArithmeticFusedGradedLookup.state_ren,
 start_ren,ArithmeticFusedFutureComputedEntry.joined_ren,ArithmeticFusedResidualResult.point_ren,
 !classified_rename,!replaced_rename,ArithmeticFusedIndexedApplicationRead.computed_ren.
 rewrite (class_ren s i), (target_ren s i), (local_ren s v i), (interp_ren s i),
 (ArithmeticFusedFutureGuardedFrame.worlds_ren s v i),(ArithmeticFusedIndexedNestedTotal.seed_ren s i),
 (ArithmeticFusedFutureWindow.narrow_ren v (A.horizon p) (A.insertion0 p) i),
 !ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Definition result G O s v p w z q k CT E ann tm T Cod a av b bv x Y
 (r:C.ready G s v w z) (call:ArithmeticFusedMemoryCall.inputs G O s v (A.domtype p) (A.codtype p) (A.value0 p))
 (h:derives G (data O s v p))
 (cap:derives G (A.capsule O s v p q k CT E (lam ann tm) T))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k CT ann tm T (A.rank0 p) Cod a av b bv))
 (ret:derives G (End0.body_return O s v p q k CT E ann tm Cod b x Y)):derives G (A.output O s v p).
Proof.
 pose (st:=C.facts r C.Started). pose (mk:=ArithmeticFusedCapturedNumerics.worker_conditions G s v st).
 pose (mj:=ArithmeticFusedFutureGuardedCompletion.target_model G s v st).
 pose (PF:=ArithmeticFusedApplicationRange.family s v w z).
 assert (fn:derives G (joint (local s v) (A.function p) (pi (A.domain0 p) (A.codomain p)) (lam (A.annot p) (A.body p)) (pi (A.domtype p) (A.codtype p)))) by (field h).
 assert (op:derives G (A.operand O s v p)) by (field h).
 assert (ty:derives G (low s v (A.classifier p) (A.type0 p))) by (field h).
 assert (sub:derives G (low s v (app (A.function p)(A.argument p)) (A.result0 p))) by (field h).
 pose (arg:=and_left _ _ _ op).
 pose (bodyrows:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ ret)))).
 assert (ey:derives G (Eq (A.result0 p) x)).
 { eapply (ArithmeticFusedIndexedNestedBody.captured G O (K s) (interpretation s) (source s) (ArithmeticFusedCapturedPrefix.target s v)
   (wr s v) (bound s) q (Succ q) (tick v) (seed0 s) (L O (Succ (A.grade p))) k CT E (depth v)(context v)(env v)
   (A.function p)(A.argument p) ann tm T (A.annot p)(A.body p)(A.value0 p)(pi (A.domtype p)(A.codtype p))(A.domtype p) Cod b (A.rank0 p) x Y (A.result0 p));
 [exact mk|exact mj|exact (and_left _ _ _ cap)|exact ret|field (and_left _ _ _ fn)|field (and_left _ _ _ arg)|
  field (and_left _ _ _ (and_right _ _ _ fn))|field (and_left _ _ _ (and_right _ _ _ arg))|exact sub]. }
 assert (eV:derives G (Eq Y (A.type0 p))).
 { eapply ArithmeticFusedIndexedNestedClassifier.captured;
 [exact mk|exact (ArithmeticFusedIndexedNestedClassifierPhysical.models _ s v st)|exact (and_left _ _ _ cap)|exact formed|exact ret|field h]. }
 pose proof (ArithmeticFusedIndexedNestedTotal.total G O s v w z (source s) (lam (A.annot p) (A.body p)) q k CT E ann tm T (A.rank0 p) Cod a av b bv
   (A.domtype p) (A.codtype p) (A.value0 p) (A.argument p) (A.domain0 p) (A.grade p) PF (A.horizon p) x Y r (ltac:(field h)) (ltac:(field h)) (ltac:(field h))
   call cap formed op (ltac:(intros H i mv rs ns sel rt nt wt it ss vv ob phase pp setup;
   pose proof (mv _ (ArithmeticFusedFutureWindow.prefix G s v st)) as mt;
   rewrite ArithmeticTypingOffsetSetup.conditions_rename,target_ren in mt;
   exact (ArithmeticFusedFramedPaid.rules H ob ss vv (Succ (rename_term i k))
    (ext (rename_term i CT) (rename_term i ann)) rs ns sel rt nt wt it (rename_term i (A.grade p))
    (R.remembered ob (R.F.ren i PF)) (rename_term i (A.horizon p)) setup mt))) ret) as valid.
 assert (at_body:derives G (joint (local s (A.next v p)) (app (A.function p)(A.argument p)) (A.classifier p) x Y)).
 { eapply (ArithmeticFusedOuterContractedJoint.join G s v w z (A.horizon p)(A.insertion0 p)(L O (A.grade p))(seed0 s));
   [exact r|field h| | |field bodyrows|field bodyrows| |exact valid].
   - eapply ArithmeticFactTransport.transport;[|exact sub];repeat first [split|exact ey|apply eq_reflexivity|exact tt].
   - eapply ArithmeticFactTransport.transport;[|exact ty];repeat first [split|apply eq_reflexivity|apply symmetry;exact eV|exact tt].
   - apply imp_intro,imp_intro,under,under;field h. }
 pose (at_named:=ArithmeticFusedIndexedNestedJoin.subject G _ _ _ _ _ _ at_body (symmetry _ _ _ ey)).
 eapply End0.result;[exact r|exact call| |exact cap|exact formed|exact ret].
 unfold A.req;do 7 (apply and_intro;[field h|]);exact (ArithmeticFusedIndexedNestedJoin.classifier G _ _ _ _ _ _ at_named eV).
Defined.
End ArithmeticFusedOuterContractedReturn.
Print Assumptions ArithmeticFusedOuterContractedReturn.result.

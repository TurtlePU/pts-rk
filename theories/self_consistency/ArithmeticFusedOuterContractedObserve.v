(** Open a computed head and its operational return before constructing the caller observation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedResidualResult
 ArithmeticFusedMemoryCall ArithmeticFusedCapturedActivation ArithmeticFusedCapturedMemory ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedOrigin
 ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedCapturedSlots ArithmeticFusedFramedFunding ArithmeticFusedPrepaidBudgetScale ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedOuterContractedReturn ArithmeticFusedIndexedNestedRequest ArithmeticFusedIndexedNestedTotal ArithmeticFusedIndexedNestedEndpoint ArithmeticWorkerBodyParallelResetGrade ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedOuterContractedObserve.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module A:=ArithmeticFusedIndexedNestedRequest.ArithmeticFusedIndexedNestedRequest.
Module End0:=ArithmeticFusedIndexedNestedEndpoint.ArithmeticFusedIndexedNestedEndpoint.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module I:=ArithmeticFusedMemoryCall.ArithmeticFusedMemoryCall.
Module B:=ArithmeticFusedCapturedSlotOriginReturn.ArithmeticFusedCapturedSlotOriginReturn.
Module P:=ArithmeticFusedCapturedPrefix.ArithmeticFusedCapturedPrefix.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed. Local Abbreviation level:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Local Ltac move_at n bound0 G s v w z p O r call req i mv rd ca data here0:=
 pose (i:=fun j:nat=>n+j);
 match goal with |-derives (?aa::?H) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised n bound0 G aa);
 pose proof (here H aa) as here0 end;
 pose (rd:=C.transport _ _ i s v w z mv r);
 pose (ca:=I.transfer _ _ i O s v (A.domtype p) (A.codtype p) (A.value0 p) mv call);
 pose proof (mv _ req) as data;rewrite ArithmeticFusedOuterContractedReturn.data_ren in data.
Section Observe.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (p:A.arguments) (w z:term)
 (r:C.ready G s v w z) (call:I.inputs G O s v (A.domtype p) (A.codtype p) (A.value0 p))
 (request:derives G (ArithmeticFusedOuterContractedReturn.data O s v p)).
Definition returned q k CT E ann tm T Cod a av b bv
 (cap:derives G (A.capsule O s v p q k CT E (lam ann tm) T))
 (grades:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k CT ann tm T (A.rank0 p) Cod a av b bv)):
 derives G (A.output O s v p).
Proof.
 pose proof (B.total G O (source s) s v (lam (A.annot p)(A.body p)) q k CT E ann tm T (A.rank0 p) Cod a av b bv (A.domtype p) (A.codtype p) (A.value0 p)
 (seed0 s) (level O (Succ (A.grade p))) (A.argument p) (A.domain0 p) (I.activation call) (I.size call) cap grades (I.initial call)
 (I.reserve call) (I.argument call) (I.product_price call) (ltac:(field request))) as answer.
 eapply eliminate;[|exact answer]. unfold raise;rewrite A.output_ren.
 move_at 2 (ArithmeticFusedCapturedNumerics.width O s) G s v w z p O r call request i mv rd ca data output_pair.
 pose proof (mv _ cap) as old;rewrite A.capsule_ren,ArithmeticBinaryConstructors.binary_rename in old.
 pose proof (mv _ grades) as gr;rewrite ArithmeticWorkerBodyParallelResetGrade.fields_rename in gr.
 eapply (ArithmeticFusedOuterContractedReturn.result _ (rename_parameters i O) (move_setup i s)(move_frame i v)(A.map (rn i) p)(rn i w)(rn i z)
 (rn i q)(rn i k)(rn i CT)(rn i E)(rn i ann)(rn i tm)(rn i T)(rn i Cod)(rn i a)(rn i av)(rn i b)(rn i bv)(Var 1)(Var 0)
 rd ca data old gr).
 unfold End0.body_return.
 rewrite <-(source_ren s i),<-(interp_ren s i),<-(P.target_ren s v i),<-(ArithmeticFusedFutureGuardedFrame.worlds_ren s v i),
  <-(ArithmeticFusedIndexedNestedTotal.seed_ren s i).
 match goal with |-derives ?J _=>change (derives J (B.returned (rename_parameters i O) (rename_parameters i (ArithmeticWorkerConstructionSetup.source (worker s))) (rename_parameters i (interpretation s))
  (ArithmeticTypingOffsetParameters.rename_parameters i (source s))(ArithmeticTypingOffsetParameters.rename_parameters i (P.target s v))
  (ArithmeticFusedFutureGuardedWorld.ren i (ArithmeticFusedFutureGuardedFrame.worlds s v)) (rn i (bound s)) (rn i (Succ q)) (rn i (tick v))
  (rn i (seed0 s)) (rn i (level O (Succ (A.grade p)))) (rn i (Succ k)) (binary GExtend (rn i CT)(rn i ann)) (rn i (depth v)) (rn i (context v))
  (binary GExtend (rn i E)(rn i (A.value0 p))) (rn i tm)(rn i Cod)(rn i b)(rn i (A.rank0 p))(Var 1)(Var 0))) end.
 rewrite <-(ArithmeticBinaryConstructors.binary_rename GExtend CT ann i),<-(ArithmeticBinaryConstructors.binary_rename GExtend E (A.value0 p) i).
 exact output_pair.
Defined.
End Observe.
Section More.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (p:A.arguments) (w z:term)
 (r:C.ready G s v w z) (call:I.inputs G O s v (A.domtype p) (A.codtype p) (A.value0 p))
 (request:derives G (ArithmeticFusedOuterContractedReturn.data O s v p)).
Definition formed q k CT E ann tm T
 (cap:derives G (A.capsule O s v p q k CT E (lam ann tm) T))
 (opened:derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k CT ann tm T (A.rank0 p))):
 derives G (A.output O s v p).
Proof.
 eapply eliminate;[|exact opened]. unfold raise;rewrite A.output_ren.
 move_at 5 (normal_bound O) G s v w z p O r call request i mv rd ca data grades.
 pose proof (mv _ cap) as mem;rewrite A.capsule_ren,ArithmeticBinaryConstructors.binary_rename in mem.
 eapply (returned _ (rename_parameters i O)(move_setup i s)(move_frame i v)(A.map (rn i) p)(rn i w)(rn i z) rd ca data
  (rn i q)(rn i k)(rn i CT)(rn i E)(rn i ann)(rn i tm)(rn i T)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0) mem grades).
Defined.
End More.
Section More.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (p:A.arguments) (w z:term)
 (r:C.ready G s v w z) (call:I.inputs G O s v (A.domtype p) (A.codtype p) (A.value0 p))
 (request:derives G (ArithmeticFusedOuterContractedReturn.data O s v p)).
Definition located q k CT E t T
 (cap:derives G (A.capsule O s v p q k CT E t T))
 (opened:derives G (ArithmeticFusedCapturedOrigin.proper O k CT t T (A.rank0 p))):
 derives G (A.output O s v p).
Proof.
 eapply eliminate;[|exact opened]. unfold raise;rewrite A.output_ren.
 move_at 2 t G s v w z p O r call request i mv rd ca data shape.
 pose proof (mv _ cap) as mem;rewrite A.capsule_ren in mem.
 eapply (formed _ (rename_parameters i O)(move_setup i s)(move_frame i v)(A.map (rn i) p)(rn i w)(rn i z) rd ca data
  (rn i q)(rn i k)(rn i CT)(rn i E)(Var 1)(Var 0)(rn i T));[|exact (and_right _ _ _ shape)].
 apply and_intro;[|exact (and_right _ _ _ mem)].
 eapply I.literal_origin;[exact (and_left _ _ _ shape)|exact (and_left _ _ _ mem)].
Defined.
End More.
Section More.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (p:A.arguments) (w z:term)
 (r:C.ready G s v w z) (call:I.inputs G O s v (A.domtype p) (A.codtype p) (A.value0 p))
 (request:derives G (ArithmeticFusedOuterContractedReturn.data O s v p)).
Definition computed (opening:derives G (A.origin0 O s v p)):derives G (A.output O s v p).
Proof.
 eapply eliminate;[|exact opening]. unfold raise;rewrite A.output_ren.
 move_at 6 (ArithmeticFusedCapturedMemory.origin_box O (bound s)) G s v w z p O r call request i mv rd ca data snapshot.
 pose (nexts:=move_setup i s);pose (nextv:=move_frame i v);pose (np:=A.map (rn i) p).
 match goal with |-derives ?H _=>assert (mem:derives H (A.capsule (rename_parameters i O) nexts nextv np (Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0))) end.
 { unfold A.capsule,nexts,nextv,np.
   rewrite <-(source_ren s i),<-(interp_ren s i),<-(P.target_ren s v i),<-(ArithmeticFusedFutureGuardedFrame.worlds_ren s v i),
    <-(ArithmeticFusedIndexedNestedTotal.seed_ren s i).
   cbn [A.map A.annot A.body A.domtype A.codtype];rewrite <-(ArithmeticBinaryConstructors.binary_rename TLam (A.annot p)(A.body p) i),
    <-(ArithmeticBinaryConstructors.binary_rename TPi (A.domtype p)(A.codtype p) i).
   exact snapshot. }
 eapply (located _ (rename_parameters i O) nexts nextv np (rn i w)(rn i z) rd ca data (Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0) mem).
 eapply (ArithmeticFusedCapturedActivation.proper _ (rename_parameters i O)(source nexts) nexts nextv
  (lam (A.annot np)(A.body np)) (pi (A.domtype np)(A.codtype np)) (Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(A.rank0 np)(A.domtype np)(A.codtype np)
  (I.activation ca));[exact (and_left _ _ _ mem)|apply eq_reflexivity|field data].
Defined.
End More.
End ArithmeticFusedOuterContractedObserve.
Print Assumptions ArithmeticFusedOuterContractedObserve.returned.
Print Assumptions ArithmeticFusedOuterContractedObserve.computed.

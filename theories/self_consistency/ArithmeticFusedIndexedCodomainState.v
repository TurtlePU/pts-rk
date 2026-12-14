(** The fresh variable and the compact shift fit at the same physical
    source binder. The strict original child supplies its own arity,
    declaration lookup scopes and a bound on the fresh term code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNumeralDeductions
 ArithmeticStructuralCallBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticFusedZeroSelection ArithmeticFusedRankOneResetReplay ArithmeticHereditaryNormalOperations ArithmeticScopeCarrier ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticHereditaryConstructors ArithmeticHereditaryProgram
 ArithmeticNormalEnvironmentConstructors ArithmeticTypedLiftFresh ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticFusedClosureBudget ArithmeticFusedClosureIndex ArithmeticFusedCapturedNumerics ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureEnvironmentStep ArithmeticFusedRankOneReplaySyntax ArithmeticFusedClosureShiftEnvironment ArithmeticFusedSpineImages
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedSpineExtension ArithmeticUniformRawReplacement ArithmeticOffsetIdentityBudget
 ArithmeticModelCarrier ArithmeticJointApplicationBounds ArithmeticFusedLookupScopes ArithmeticFusedIndexedFormation ArithmeticFusedTerminalEnvironment.
Module ArithmeticFusedIndexedCodomainState.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module Z:=ArithmeticFusedIndexedFormation.ArithmeticFusedIndexedFormation.
Module T:=ArithmeticFusedClosureShiftEnvironment.ArithmeticFusedClosureShiftEnvironment.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation bnd:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation live:=ArithmeticFusedClosureIndex.live.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar (nc 0)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].

Section Child.
Context (G:list formula) (O J:parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (L:ArithmeticOffsetEnvironmentSetup.parameters) (w h q tick k C A t B n E Y:term).
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Context (fixed:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W L J m))
 (mo:derives G (conditions O)) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m))
 (width:derives G (Le (ArithmeticFusedZeroSelection.old O) w))
 (original:derives G (typing O (Succ k) (ext C A) t B))
 (spent:derives G (live q k tick)) (time:derives G (Le (Succ tick) h))
 (depth:derives G (Le (Succ n) m)) (store:derives G (stored (val m) q E))
 (sc:derives G (scoped (K W) n k E)) (ne:derives G (ArithmeticHereditaryNormalSyntax.environment (K W) n E))
 (images:derives G (ArithmeticFusedSpineImages.images (K W) k E))
 (shift0:derives G (ArithmeticSupportedLiftResult.shifted (K W) E Y)).
Let room:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m):=ltac:(field fixed).
Let mk:derives G (conditions (K W)):=ltac:(field room).
Let nb:=transitive G _ _ _ (ArithmeticFusedCapturedNumerics.normal_old G O) width.
Let wm:derives G (Le w m):=ltac:(unfold m,ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick).
Let whole:=transitive G _ _ _ nb wm.
Definition arity:derives G (Le (Succ k) w).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Succ k;ext C A;t;B] 0 original)|exact nb]. Defined.
Definition fresh_price:derives G (Le fresh (val m)).
Proof.
 eapply transitive with (t:=ext C A);[apply ArithmeticStructuralCallBounds.pair_monotone;
  [apply (ArithmeticNumeralDeductions.order 27 5);lia|apply zero]|].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Succ k;ext C A;t;B] 1 original)|].
 eapply transitive;[exact whole|apply ArithmeticFusedAtomicAppendBudget.sibling].
Defined.
Definition credit:derives G (And (live (Succ (Succ q)) (Succ k) (Succ tick)) (Le (Succ (Succ q)) m)).
Proof. pose proof (ArithmeticFusedClosureIndex.live_shift _ _ _ _ spent) as moved.
 apply and_intro;[exact (ArithmeticFusedClosureIndex.live_append _ _ _ _ moved)|
 exact (ArithmeticFusedClosureIndex.live_append_room _ w h _ _ _ moved arity time)]. Defined.
Let storedY:=ArithmeticFusedClosureBudget.shift _ _ (val m) q E Y mk shift0 store.
Definition bound:derives G (Le (lift Y) (bnd m)).
Proof. exact (and_right _ _ _ (ArithmeticFusedClosureBudget.step _ m (Succ q) Y fresh (and_right _ _ _ credit) storedY fresh_price)). Defined.
Let b:=bnd m.
Let parent_credit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_right _ _ _ credit)).
Let base:=ArithmeticFusedClosureBudget.bound _ m q E parent_credit store.
Let bn:=transitive _ _ _ _ depth (ArithmeticFusedAtomicAppendBudget.original _ m).
Let bk:=transitive _ _ _ _ arity (transitive _ _ _ _ wm (ArithmeticFusedAtomicAppendBudget.original _ m)).
Definition tail:derives G (T.result (K W) n k Y).
Proof. eapply (T.transport _ J (K W) m n k E Y);[exact room|].
 unfold T.data;do 6 (apply and_intro;[first[exact sc|exact ne|exact shift0|exact base|
  exact (ArithmeticCallBounds.forget_successor _ _ _ bn)|exact (ArithmeticCallBounds.forget_successor _ _ _ bk)]|]);exact images.
Defined.
Let envroom:=ArithmeticFusedAtomicAppendBudget.support _ W L J m fixed.
Definition state:derives G (ArithmeticFusedSpineExtension.state (K W) (Succ n) (Succ k) (lift Y)).
Proof.
 assert (freshb:derives G (Le fresh b)) by (eapply transitive;[exact fresh_price|unfold b,bnd,ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick]).
 assert (wf:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [Succ n;Succ k;lift Y]) (worker_bound (K W)))).
 { eapply transitive;[exact (ArithmeticUniformRawReplacement.environment_bound G b _ _ _ bn bk bound)|field envroom]. }
 apply and_intro.
 - eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ mk)|field tail| |exact wf].
   eapply (ArithmeticScopeConstructors.leaf G true);[exact (original_model _ _ mk)|
    apply ArithmeticNumericConstructors.zero;[exact (original_model _ _ mk)|exact (and_left _ _ _ (capacities _ _ mk))]|
    apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
   eapply ArithmeticScopeCarrier.head_bound;[exact (ArithmeticFusedAtomicAppendBudget.scope G J (K W) m room)|exact bn|exact freshb].
 - eapply ArithmeticNormalEnvironmentConstructors.lifted_normal;[exact (original_model _ _ mk)|exact (normal_model _ _ mk)|
    exact (entry_model _ _ mk)|exact (worker_model _ _ mk)|exact (capacities _ _ mk)| | |exact ne|exact shift0].
   + eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply ArithmeticCallBounds.forget_successor.
     eapply ArithmeticHereditaryNormalOperations.root_field with (xs:=[Succ n;Succ k;lift Y]) (i:=0);exact wf.
   + exact (ArithmeticHereditaryNormalOperations.root_field G (K W) ArithmeticHereditaryProgram.EnvScope [Succ n;Succ k;lift Y] 2 wf).
Defined.
Definition support S (cover:derives G (ArithmeticFusedTerminalEnvironment.covers (K W) S)):
 derives G (Z.support O (K W) S b (Succ n) (Succ k) (ext C A) (lift Y)).
Proof.
 unfold Z.support;do 9 (apply and_intro;[first[exact mk|field cover|exact (ArithmeticFusedAtomicAppendBudget.zero _ J (K W) m room)|
 exact (ArithmeticFusedAtomicAppendBudget.lookups _ J (K W) m room)|exact bn|exact bk|exact bound|
 solve [eapply transitive;[apply ArithmeticOffsetIdentityBudget.syntax_price|eapply transitive;[exact reserve|apply ArithmeticFusedAtomicAppendBudget.original]]]]|]).
 apply and_intro.
 - eapply (ArithmeticFusedLookupScopes.of_typing G O (K W) m (Succ k) (ext C A) t B);[exact mo|exact mk|exact reserve|field room|exact original].
 - eapply ArithmeticFusedSpineImages.append;[exact mk|field tail|apply ArithmeticTypedLiftFresh.variable_not_lambda].
Defined.
Definition classifier a av (typed:derives G (typing O (Succ k) (ext C A) t (unary TSort a)))
 (grade:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Natural [a;av])):
 derives G (replaced (K W) Zero (Succ n) (lift Y) (unary TSort a) (unary TSort a)).
Proof.
 pose (H:=ArithmeticUniformRawReplacement.size b).
 pose proof (ArithmeticFusedAtomicAppendBudget.input_size G b) as bh.
 assert (ba:derives G (Le (unary TSort a) b)).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Succ k;ext C A;t;unary TSort a] 3 typed)|].
   eapply transitive;[exact whole|apply ArithmeticFusedAtomicAppendBudget.original]. }
 assert (os:derives G (Le (syntax_bound O) (syntax_bound (K W)))).
 { eapply transitive;[exact (ArithmeticOffsetIdentityBudget.syntax_price G O)|eapply transitive;[exact reserve|]].
   eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_price|field room]. }
 eapply ArithmeticHereditaryConstructors.replace_sort;[exact (worker_model _ _ mk)| |].
 - eapply (ArithmeticScopeConstructors.leaf _ false);[exact (original_model _ _ mk)|
    eapply ArithmeticModelCarrier.original_fact;[exact os|exact (original_model _ _ mo)|exact (original_model _ _ mk)|exact grade]|
    apply eq_reflexivity|eapply ArithmeticScopeCarrier.head_bound;[exact (ArithmeticFusedAtomicAppendBudget.scope _ J (K W) m room)|exact bn|exact ba]].
 - eapply transitive with (t:=ArithmeticJointApplicationBounds.replace_limit H).
   + unfold ArithmeticJointApplicationBounds.replace_limit,ArithmeticHereditaryProgram.query,invoke.
     apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
     do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[first[apply zero|exact (transitive _ _ _ _ bn bh)|
      exact (transitive _ _ _ _ bound bh)|solve[eapply transitive;[exact (transitive _ _ _ _ ba bh)|apply ArithmeticJointApplicationBounds.node_cover]]]|]);apply reflexive.
   + eapply transitive;[apply ArithmeticJointApplicationBounds.replace_cover|field (ArithmeticFusedAtomicAppendBudget.zero G J (K W) m room)].
Defined.
End Child.
End ArithmeticFusedIndexedCodomainState.
Print Assumptions ArithmeticFusedIndexedCodomainState.classifier.
Print Assumptions ArithmeticFusedIndexedCodomainState.state.
Print Assumptions ArithmeticFusedIndexedCodomainState.support.

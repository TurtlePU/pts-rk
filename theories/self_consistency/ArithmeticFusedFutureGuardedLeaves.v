(** Guarded typing of the actual computed leaf outputs.  Stored witnesses
    are replayed into the compact worker; its proved functionality identifies
    both the subject and classifier, before their guarded typing is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticNaturalHeadRecovery ArithmeticFusedZeroSelection ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality
 ArithmeticFusedBinderAssembly ArithmeticWorkerConstructionSetup ArithmeticFusedRankOneReplaySyntax ArithmeticFusedZeroBinderBudget
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureWorldEnvironment
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticModelCarrier ArithmeticTypedModelSyntax
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameAnchor ArithmeticBinderPrefixes
 ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionLeaves ArithmeticFusedFutureLeaves ArithmeticTypingLeafSteps ArithmeticFactTransport
 ArithmeticFusedFutureGuardedResult ArithmeticBoundedBlockMapping.
Module ArithmeticFusedFutureGuardedLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation guarded:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation joined s v:=(ArithmeticFusedFutureComputedEntry.joined (local s v)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].

Definition values G P n D t A u V (et:derives G (Eq t u)) (ea:derives G (Eq A V))
 (h:derives G (guarded P n D t A)):derives G (guarded P n D u V).
Proof.
 assert (h1:derives G (guarded P n D u A)).
 { pose proof (eq_subst G t u (guarded (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S P)
   (shift_term n) (shift_term D) (Var 0) (shift_term A))) as move.
   unfold inst in move;rewrite !ArithmeticFusedFutureGuardedWorld.all_sub,
   !ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in move;
   cbn [subst_term replace_zero] in move;exact (move et h). }
 pose proof (eq_subst G A V (guarded (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S P)
  (shift_term n) (shift_term D) (shift_term u) (Var 0))) as move.
 unfold inst in move;rewrite !ArithmeticFusedFutureGuardedWorld.all_sub,
 !ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in move;
 cbn [subst_term replace_zero] in move;exact (move ea h1).
Defined.

Definition numeral G s v a i (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i])):
 derives G (fact (syntax_table (K s)) (Succ (syntax_bound (K s))) Natural [a;i]).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 assert (mk:derives G (conditions (K s))) by (field (and_left _ _ _ rr)).
 eapply (ArithmeticNaturalHeadRecovery.bounded _ (syntax_bound (classifier s)) (syntax_table (classifier s))
  _ _ a i (ArithmeticFusedRankOneReplaySyntax.visible (bound s)));
 [exact (original_model _ _ ltac:(field rr))|exact (original_model _ _ mk)| |exact num|].
 - eapply transitive;[|let b:=constr:(and_left _ _ _ rr) in field b].
   unfold ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Natural [a;i] 0 num)|].
   eapply transitive;[field rr|].
   unfold ArithmeticFusedRankOneReplaySyntax.visible,ArithmeticFusedZeroBinderBudget.data.
   eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
Defined.

Definition variable_values G s v a i A u V x X (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (row:derives G (ArithmeticFusedFutureGuardedFrame.point s v i A x X))
 (out:derives G (joined s v (unary TVar a) A u V)):
 derives G (And (Eq x u) (Eq X V)).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 pose proof (ArithmeticFusedFutureLiftedReplay.recover _ _ _ _ _ _ _ _ _ i A x X rr bi lk
  ltac:(field (and_left _ _ _ row)) ltac:(field (and_left _ _ _ row))) as replay.
 pose proof (ArithmeticFusedBinderAssembly.functional _ (K s) ltac:(field (and_left _ _ _ rr))) as functional.
 apply and_intro.
 - eapply (ArithmeticHereditaryFunctionLeaves.variable_value _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) a i x u);
   [exact functional|exact (numeral _ _ _ _ _ h num)|field replay|field (and_left _ _ _ (and_right _ _ _ out))].
 - eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) A X V);
   [exact functional|field replay|field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ out)))].
Defined.
Definition variable_at G s v a i A u V x X (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (row:derives G (ArithmeticFusedFutureGuardedFrame.point s v i A x X))
 (out:derives G (joined s v (unary TVar a) A u V)):
 derives G (guarded (worlds s v) (depth v) (context v) u V).
Proof.
 pose proof (variable_values G s v a i A u V x X h num bi lk row out) as same.
 eapply values;[exact (and_left _ _ _ same)|exact (and_right _ _ _ same)|field row].
Defined.
Definition variable G s v a i A u V (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (out:derives G (joined s v (unary TVar a) A u V)):
 derives G (guarded (worlds s v) (depth v) (context v) u V).
Proof.
 pose proof (push 2 (storage v) G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 2 (storage v) G _ num) as nn;unfold raise in nn;rewrite fact_rename in nn.
 pose proof (push 2 (storage v) G _ bi) as bb.
 pose proof (push 2 (storage v) G _ lk) as ll;unfold raise in ll;rewrite lookup_rename,class_ren in ll.
 pose proof (push 2 (storage v) G _ out) as oo;unfold raise in oo;
 rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 eapply (eliminate 2 (storage v));[|exact (ArithmeticFusedFutureGuardedFrame.construct _ _ _ _ _ h st bi lk)].
 unfold raise;rewrite ArithmeticFusedFutureGuardedWorld.all_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 eapply (variable_at _ (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v)
  (up 2 a) (up 2 i) (up 2 A) (up 2 u) (up 2 V) (Var 1) (Var 0));
 [apply under;exact hh|rewrite <-class_ren;apply under;exact nn|apply under;exact bb|apply under;exact ll|apply here|].
 apply under;exact oo.
Defined.
Definition context_scope G s v (h:derives G (start s v)):
 derives G (fact (ArithmeticTypingOffsetParameters.scope_table (target s))
  (Succ (ArithmeticTypingOffsetParameters.scope_bound (target s))) Context [depth v;context v]).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as frame.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))) as prefix.
 pose proof (ArithmeticFusedFutureFrameAnchor.anchor _ (origin s) (worker s) (tables s)
  (original_ctx s) (original_target s) (width s) (bound s) (price s) (duration s) ltac:(field h)
  (physical s) (tick v) (clock v) (cost v) (source_depth v) (target_depth v) (passed v)
  (arity v) (domain v) (depth v) (context v) frame (remaining v) ltac:(field h) ltac:(field h) ltac:(field h)) as anchor.
 eapply ArithmeticBinderPrefixes.first;[apply symmetry;field prefix|field anchor].
Defined.

Definition source_fact G s v op xs (h:derives G (start s v))
 (src:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) op xs)):
 derives G (fact (ArithmeticTypingOffsetParameters.src_original (target s))
  (Succ (ArithmeticTypingOffsetParameters.src_bound (target s))) op xs).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 assert (mq:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 eapply (ArithmeticModelCarrier.original_fact _ (syntax_bound (classifier s)) _ (syntax_table (classifier s)));
 [|exact (original_model _ _ ltac:(field rr))|exact (ArithmeticTypingOffsetSetup.source_original _ _ mq)|exact src].
 eapply transitive;[field rr|].
 change (derives G (Le (bound s) (ArithmeticFusedFutureObserverChoice.input_at
  (origin s) (worker s) (width s) (bound s) (price s) (duration s)
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))))).
 unfold ArithmeticFusedFutureObserverChoice.input_at;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition source_numeral G s v a i (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i])):
 derives G (fact (ArithmeticTypingOffsetParameters.src_original (target s))
  (Succ (ArithmeticTypingOffsetParameters.src_bound (target s))) Natural [a;i]).
Proof. exact (source_fact _ _ _ _ _ h num). Defined.

Definition restrict G P n D t A (h:derives G (ArithmeticFusedFutureInsertions.all
 (ArithmeticFusedFutureGuardedWorld.core P) n D t A)):derives G (guarded P n D t A).
Proof.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box (ArithmeticFusedFutureGuardedWorld.core P)) G _ h) as hh;
 unfold raise in hh;rewrite ArithmeticFusedFutureInsertions.all_ren in hh.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (ArithmeticFusedFutureInsertions.use _ _ _ _ _ _ (Var 5) (Var 4) (Var 3) (Var 2));
 [apply under;exact hh|].
 match goal with |-derives (?f::?g) _=>pose proof (here g f) as q end.
 apply and_intro;[field (and_left _ _ _ q)|field (and_right _ _ _ q)].
Defined.

Definition sort_calls G s v a i u V (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (subject:derives G (replaced (K s) (Succ Zero) (depth v) (env v) (unary TSort a) u))
 (type:derives G (replaced (K s) (Succ Zero) (depth v) (env v) (unary TSort (nc 0)) V)):
 derives G (guarded (worlds s v) (depth v) (context v) u V).
Proof.
 assert (mk:derives G (conditions (K s))).
 { assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
   (bound s) (arity v) (domain v) (depth v) (env v))) by (field h);field (and_left _ _ _ rr). }
 pose proof (ArithmeticFusedBinderAssembly.functional _ _ mk) as functional.
 eapply (values _ _ _ _ (unary TSort a) (unary TSort (nc 0))).
 - exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) a u functional subject).
 - exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) (nc 0) V functional type).
 - apply restrict;eapply ArithmeticFusedFutureInsertionLeaves.universe;
   [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))|
   exact (context_scope _ _ _ h)|exact (source_numeral _ _ _ _ _ h num)].
Defined.
Definition sort G s v a i u V (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (out:derives G (joined s v (unary TSort a) (unary TSort (nc 0)) u V)):
 derives G (guarded (worlds s v) (depth v) (context v) u V).
Proof. eapply sort_calls;[exact h|exact num|field (and_left _ _ _ (and_right _ _ _ out))|
 field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ out)))]. Defined.

Definition leaf G (kind:bool) s v a A u V (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (unary (ArithmeticTypingLeafSteps.tag kind) a) A))
 (out:derives G (joined s v (unary (ArithmeticTypingLeafSteps.tag kind) a) A u V)):
 derives G (guarded (worlds s v) (depth v) (context v) u V).
Proof.
 eapply (ArithmeticFusedFutureLeaves.read _ kind (classifier s) (arity v) (domain v) a A);
 [field h|exact ty|].
 intros J f move i num data.
 pose proof (move _ h) as hh;rewrite start_ren in hh.
 pose proof (move _ st) as ss;rewrite stored_ren_for in ss.
 pose proof (move _ out) as oo;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 rewrite ArithmeticFusedFutureGuardedWorld.all_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren.
 rewrite class_ren in data.
 destruct kind;cbn [ArithmeticTypingLeafSteps.tag] in oo.
 - eapply (variable _ (move_setup f s) (move_frame f v) (rename_term f a) i (rename_term f A));
   [exact hh|exact ss|rewrite <-class_ren;exact num|field data|field data|exact oo].
 - eapply (sort_calls _ (move_setup f s) (move_frame f v) (rename_term f a) i);
   [exact hh|rewrite <-class_ren;exact num|field (and_left _ _ _ (and_right _ _ _ oo))|].
   eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ oo))))].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact data|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Local Definition raised_leaf G s v kind a A u V
 (h:derives G (ArithmeticFusedFutureComputedEntry.joined (ArithmeticFusedFutureWorldEnvironment.lift 2 (local s v))
  (up 2 (unary (ArithmeticTypingLeafSteps.tag kind) a)) (up 2 A) u V)):
 derives G (joined (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v)
  (unary (ArithmeticTypingLeafSteps.tag kind) (up 2 a)) (up 2 A) u V).
Proof.
 change (ArithmeticFusedFutureWorldEnvironment.lift 2 (local s v)) with
  (ArithmeticFusedFutureWorldEnvironment.ren (fun j=>2+j) (local s v)) in h.
 rewrite local_ren in h.
 change (up 2 (unary (ArithmeticTypingLeafSteps.tag kind) a)) with
  (rename_term (fun j=>2+j) (unary (ArithmeticTypingLeafSteps.tag kind) a)) in h.
 rewrite ArithmeticArgumentPruning.unary_rename in h;exact h.
Defined.
Definition result G (kind:bool) s v a A B (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (ty:derives G (typing (classifier s) (arity v) (domain v) (unary (ArithmeticTypingLeafSteps.tag kind) a) A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.result (local s v) B (unary (ArithmeticTypingLeafSteps.tag kind) a) A)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (worlds s v) B
  (unary (ArithmeticTypingLeafSteps.tag kind) a) A).
Proof.
 pose proof (push 2 B G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 2 B G _ st) as ss;unfold raise in ss;rewrite stored_ren_for in ss.
 pose proof (push 2 B G _ ty) as tt;unfold raise in tt;rewrite typing_rename,class_ren,ArithmeticArgumentPruning.unary_rename in tt.
 unfold ArithmeticFusedFutureGuardedResult.result,ArithmeticFusedFutureComputedEntry.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact out].
 match goal with |-derives (?f::?g) _=>pose proof (here g f) as q end.
 apply and_intro;[exact q|].
 change (ArithmeticFusedFutureGuardedWorld.up0 2 (worlds s v)) with
  (ArithmeticFusedFutureGuardedWorld.ren (fun j=>2+j) (worlds s v)).
 rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren.
 eapply (leaf _ kind (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 a) (up 2 A) (Var 1) (Var 0));
 [apply under;exact hh|apply under;exact ss|apply under;exact tt|].
 exact (raised_leaf _ s v kind a A (Var 1) (Var 0) q).
Defined.
End ArithmeticFusedFutureGuardedLeaves.
Print Assumptions ArithmeticFusedFutureGuardedLeaves.numeral.
Print Assumptions ArithmeticFusedFutureGuardedLeaves.variable_at.
Print Assumptions ArithmeticFusedFutureGuardedLeaves.variable.
Print Assumptions ArithmeticFusedFutureGuardedLeaves.sort.
Print Assumptions ArithmeticFusedFutureGuardedLeaves.leaf.
Print Assumptions ArithmeticFusedFutureGuardedLeaves.result.

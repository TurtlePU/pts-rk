(** The small original observer is a separate, bounded invariant of the
    actual physical frame. A variable reads the same image as the compact
    worker, without remembering its changing classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFunctionLeaves
 ArithmeticWorkerConstructionSetup ArithmeticFusedBinderAssembly ArithmeticTypingOffsetParameters
 ArithmeticRetainedSourceOrigin ArithmeticRetainedLambdaMemory ArithmeticRetainedLambdaMemoryLift
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureBinderReturn ArithmeticSupportedLiftFrame ArithmeticBoundedWorkerSetup
 ArithmeticSupportedLiftInstances ArithmeticRetainedSourceClassifier ArithmeticRetainedLambdaOrigin
 ArithmeticFusedFutureVariableOrigin ArithmeticFixedOriginSyntax ArithmeticFixedOriginInterpretation
 ArithmeticBoundedBlockMapping ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup
 ArithmeticModelCarrier ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureFrameAnchor ArithmeticSupportedLiftNumerics ArithmeticOrderDeductions ArithmeticAdditionCancellation.
Module ArithmeticFusedFutureSourceMemory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Definition memory O s v:=ArithmeticRetainedLambdaMemory.entries (origin s) O (target s) (physical s)
 (storage v) (target_depth v) (original_target s) (passed v) (arity v) (domain v) (env v).
Lemma memory_bounded O s v:bounded (memory O s v).
Proof. apply ArithmeticRetainedLambdaMemory.entries_bounded. Qed.
Lemma memory_ren O s v f:rename_formula f (memory O s v)=memory (rename_parameters f O) (move_setup f s) (move_frame f v).
Proof. unfold memory;rewrite ArithmeticRetainedLambdaMemory.entries_ren,target_ren;reflexivity. Qed.
Definition binder G O s v A T Y e I a b
 (MO:derives G (conditions (origin s)))
 (HF:derives G (ArithmeticSupportedLiftFrame.frame
  (ArithmeticSupportedLiftInstances.worker (physical s) (clock v) b) (source s) (target s)
  (ArithmeticFusedFutureBinderReturn.worker s v a)
  (storage (ArithmeticFusedFutureBinderReturn.frame s v A T Y e I))
  (passed v) (depth v) (context v) T (env v) Y))
 (old:derives G (memory O s v)):
 derives G (memory O (ArithmeticFusedFutureBinderReturn.setup s v a)
  (ArithmeticFusedFutureBinderReturn.frame s v A T Y e I)).
Proof.
 eapply ArithmeticRetainedLambdaMemoryLift.construct;
 [exact HF|exact (original_model _ _ MO)|exact old].
Defined.
Definition remembered O s v u:=ArithmeticRetainedLambdaMemory.remembers O (target s) (target_depth v)
 (original_target s) (passed v) u.
Lemma remembered_ren O s v u f:rename_formula f (remembered O s v u)=remembered
 (rename_parameters f O) (move_setup f s) (move_frame f v) (rename_term f u).
Proof. unfold remembered;rewrite ArithmeticRetainedLambdaMemory.remembers_ren,target_ren;reflexivity. Qed.
Definition variable_at G O s v a i A u V x (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v)))
 (row:derives G (ArithmeticRetainedLambdaMemory.value O (target s) (physical s)
  (target_depth v) (original_target s) (passed v) (env v) i x))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (unary TVar a) A u V)):
 derives G (remembered O s v u).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 pose proof (ArithmeticFusedFutureLiftedReplay.recover_lookup _ _ _ _ _ _ _ _ _ _ _ rr bi
  (and_left _ _ _ row)) as getx.
 pose proof (ArithmeticFusedBinderAssembly.functional _ (K s) ltac:(field (and_left _ _ _ rr))) as functional.
 eapply ArithmeticRetainedLambdaMemory.value_equal;[|exact (and_right _ _ _ row)].
 eapply (ArithmeticHereditaryFunctionLeaves.variable_value _ (ArithmeticFusedBinderAssembly.worker (K s))
  (Succ Zero) (depth v) (env v) a i x u);
 [exact functional|exact (ArithmeticFusedFutureGuardedLeaves.numeral _ _ _ _ _ h num)|exact getx|
  field (and_left _ _ _ (and_right _ _ _ out))].
Defined.
Definition variable G O s v a i A u V (h:derives G (start s v)) (st:derives G (memory O s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (origin s) (domain v) i A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (unary TVar a) A u V)):
 derives G (remembered O s v u).
Proof.
 pose proof (push 1 (storage v) G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 1 (storage v) G _ num) as nn;unfold raise in nn;rewrite fact_rename in nn.
 pose proof (push 1 (storage v) G _ bi) as bb.
 pose proof (push 1 (storage v) G _ out) as oo;unfold raise in oo;
  rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 eapply (eliminate 1 (storage v));
 [|exact (ArithmeticRetainedLambdaMemory.use_entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ st bi lk)].
 unfold raise;rewrite remembered_ren.
 eapply (variable_at _ (up_parameters 1 O) (move_setup (fun j=>1+j) s)
  (move_frame (fun j=>1+j) v) (up 1 a) (up 1 i) (up 1 A) (up 1 u) (up 1 V) (Var 0)).
 - apply under;exact hh.
 - rewrite <-class_ren;apply under;exact nn.
 - apply under;exact bb.
 - rewrite <-target_ren;apply here.
 - apply under;exact oo.
Defined.
Definition source_fact G s v op xs (mo:derives G (conditions (origin s))) (h:derives G (start s v))
 (F:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) op xs)):
 derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) op xs).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ h)) as mi.
 eapply ArithmeticModelCarrier.original_fact;
 [|exact (original_model _ _ mo)|exact (original_model _ _ ltac:(field h))|exact F].
 eapply transitive;[apply ArithmeticFusedFutureSourceReserve.syntax|
  exact (ArithmeticTypingOffsetModels.source_target_bound _ (independent s) mi)].
Defined.
Definition complete_variable G O s v a i A u V (mo:derives G (conditions (origin s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v)) (mem:derives G (memory O s v))
 (num:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (origin s) (domain v) i A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (unary TVar a) A u V))
 (head:derives G (lambda u)):
 derives G (ArithmeticRetainedSourceClassifier.at_depth O (target s) (target_depth v)
  (original_target s) (passed v) u V).
Proof.
 pose proof (source_fact _ _ _ _ _ mo h num) as numeral.
 pose proof (source_fact _ _ _ _ _ mo h lk) as lookup0.
 pose proof (ArithmeticFusedFutureVariableOrigin.variable _ _ _ _ _ _ _ _ h st numeral bi lookup0 out head) as prior.
 assert (old:derives G (ArithmeticFixedOriginSyntax.entry (target s) (target_depth v)
  (original_target s) (passed v) u V)).
 { unfold ArithmeticFixedOriginSyntax.entry.
   eapply ArithmeticBoundedBlockMapping.map_block;[eapply and_left;apply here|exact prior]. }
 assert (mp:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as joint.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ joint)))) as prefixes.
 assert (span:derives G (Le (passed v) (ArithmeticTypingOffsetParameters.amount (target s)))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field h]. }
 assert (seed:derives G (Le (context v) (ArithmeticFixedOriginInterpretation.seed (target s)))).
 { eapply transitive;[field joint|eapply transitive;
   [eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact joint|apply ArithmeticSupportedLiftNumerics.data_seed]]. }
 pose proof (ArithmeticFixedOriginInterpretation.typed _ _ _ _ _ (context v) _ _ mp span
  ltac:(field prefixes) seed old) as typed.
 eapply ArithmeticRetainedSourceClassifier.with_prefix;
 [exact mp|exact span|field h|field prefixes|exact seed| |exact (and_right _ _ _ typed)|exact head].
 eapply imp_elim;[exact (variable _ _ _ _ _ _ _ _ _ h mem numeral bi lk out)|exact head].
Defined.
End ArithmeticFusedFutureSourceMemory.
Print Assumptions ArithmeticFusedFutureSourceMemory.variable.
Print Assumptions ArithmeticFusedFutureSourceMemory.binder.
Print Assumptions ArithmeticFusedFutureSourceMemory.complete_variable.

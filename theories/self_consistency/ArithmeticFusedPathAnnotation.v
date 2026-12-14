(** Reprice an annotation at the destination of an actual offset, using
    the same node count and sort support bounds at every edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetScope
 ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticOffsetShapePreservation ArithmeticCallSyntax
 ArithmeticStructuralCallBounds ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticFusedPhysicalBinder ArithmeticScopeCarrier ArithmeticTypingOffsetReamount ArithmeticTypingOffsetTransport
 ArithmeticOffsetSubstitutionWitnesses ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionBinder
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticHereditaryNormalSetup.
Module ArithmeticFusedPathAnnotation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module O:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module C:=ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Module S:=ArithmeticOffsetShapePreservation.ArithmeticOffsetShapePreservation.
Module B:=ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation cp P:=(O.coherence (Q.substitutions P)).
Local Abbreviation cb P:=(C.completion_bound (cp P)).
Local Abbreviation ib P:=(O.source_bound (Q.substitutions P)).
Local Abbreviation it P:=(O.source_table (Q.substitutions P)).
Definition normal P n t:=fact (Q.src_aux P) (Succ (Q.src_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;t].
Definition shape w N H V T t:=And (ArithmeticBoundedTermNodes.entry N H (B.mass w) t)
 (ArithmeticWorkerBodySortSupport.fact V T (B.ceiling w) t).
Definition models P w N H V T:=And (ArithmeticTermNodesProgram.model N H)
 (And (Le (ArithmeticTermNodesProgram.query (cb P) (B.mass w)) N)
 (And (ArithmeticWorkerBodySortSupport.model V T)
      (Le (ArithmeticWorkerBodySortSupport.query (B.ceiling w) (cb P)) V))).
Definition state P w N H V T n t:=And (normal P n t) (And (shape w N H V T t) (Le t (B.code w))).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let J:=constr:(and_right _ _ _ H) in field J].

Lemma state_ren P w N H V T n t f : rename_formula f (state P w N H V T n t) =
 state (Q.rename_parameters f P) (rename_term f w) (rename_term f N) (rename_term f H)
  (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold state,shape,normal;cbn [rename_formula];
 rewrite fact_rename,ArithmeticBoundedTermNodes.entry_rename,ArithmeticWorkerBodySortSupport.fact_rename;
 cbn [rename_term];rewrite B.mass_rename,B.ceiling_rename,B.code_rename;reflexivity. Qed.
Lemma state_sub P w N H V T n t f : subst_formula f (state P w N H V T n t) =
 state (Q.subst_parameters f P) (subst_term f w) (subst_term f N) (subst_term f H)
  (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t).
Proof. unfold state,shape,normal;cbn [subst_formula];
 rewrite fact_subst,ArithmeticBoundedTermNodes.entry_subst,ArithmeticWorkerBodySortSupport.fact_subst;
 cbn [subst_term];rewrite B.code_subst;reflexivity. Qed.
Lemma state_bounded P w N H V T n t : bounded (state P w N H V T n t).
Proof. unfold state,shape,normal;repeat first [constructor|apply fact_bounded|
 apply ArithmeticBoundedTermNodes.entry_bounded|apply ArithmeticWorkerBodySortSupport.fact_bounded|apply bounded_and]. Qed.

Lemma models_ren P w N H V T f : rename_formula f (models P w N H V T) =
 models (Q.rename_parameters f P) (rename_term f w) (rename_term f N) (rename_term f H)
  (rename_term f V) (rename_term f T).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.model_rename,
 ArithmeticWorkerBodySortSupport.model_rename;
 unfold ArithmeticTermNodesProgram.query,ArithmeticWorkerBodySortSupport.query;
 cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.

Definition scope G P n t (m:derives G (valid P)) (nf:derives G (normal P n t)) :
 derives G (fact (it P) (Succ (ib P)) Scope [n;t]).
Proof. exact (ArithmeticTypingOffsetModels.scope_input_fact G P Scope [n;t] m
 (ArithmeticTypingOffsetCarrier.normal_subject G P n t m nf)). Defined.

Definition after G P w N H V T n k d t u size (m:derives G (valid P))
 (aux:derives G (models P w N H V T)) (nf:derives G (normal P n t))
 (prior:derives G (shape w N H V T t)) (cutoff:derives G (Le k n))
 (amount:derives G (Le d (Q.amount P))) (shift:derives G (off P k d t u))
 (depth:derives G (Le (Add n d) w))
 (size_room:derives G (Le (invoke Scope [w;B.code w]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound P)))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound P))) :
 derives G (state P w N H V T (Add n d) u).
Proof.
 pose proof (ArithmeticTypingOffsetModels.coherence_conditions G P m) as mc.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions G P m) as ms.
 pose proof (ArithmeticTypingOffsetModels.input_original G P m) as mi.
 pose proof (scope G P n t m nf) as sc.
 pose proof (transitive _ _ _ _ amount (ArithmeticTypingOffsetModels.amount_input_bound G P m)) as bd.
 pose proof (O.offset_capacity G _ ms) as cap.
 pose proof (C.completion_model G _ mc) as completion.
 pose (p:=S.Parameters (cp P) (ib P) (it P) n k t N H (B.mass w) V T (B.ceiling w)).
 assert (sm:derives G (S.models p)).
 { unfold S.models,p;cbn [S.offsets S.source_bound S.source S.cutoff S.depth S.subject S.node_bound S.nodes S.mass S.support_bound S.support S.payload].
   do 5 (apply and_intro;[assumption|]). exact aux. }
 pose proof (S.preserve G p d u sm prior bd shift) as shu.
 pose proof (ArithmeticOffsetScope.scope_offset G _ _ _ n k d t u mc mi cap
   (O.offset_scope_capacity G _ ms) bd cutoff sc shift) as scu.
 assert (bu:derives G (Le u (B.code w))).
 { eapply (B.price G (cb P) (C.completion_table (cp P)) N H V T w (Add n d) u);
   [apply and_intro;[exact completion|apply and_intro;field aux]|exact scu
   |exact (and_right _ _ _ shu)|exact (and_left _ _ _ shu)|exact depth]. }
 apply and_intro;[|apply and_intro;assumption].
 eapply ArithmeticFusedPhysicalBinder.recover;[exact m|exact cutoff|exact amount|exact nf|exact shift| |exact scope_room|exact normal_room].
 eapply transitive;[|exact size_room].
 unfold invoke;cbn [tuple_term].
 repeat first [exact depth|exact bu|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.

Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P0:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Definition offset_at_world G P n D d I k X t (m:derives G (valid (W.core P)))
 (world:derives G (W.world P d I n D k X)) (nf:derives G (normal (W.core P) n t)) :
 derives G (ArithmeticOffsetSubstitutionWitnesses.one (Q.substitutions (W.core P)) k d t).
Proof.
 pose proof (and_right _ _ _ world) as hw.
 pose (p:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G _ _ _ _ _ _ _ m hw) as mp.
 eapply (ArithmeticOffsetSubstitutionWitnesses.construct_one G (Q.substitutions (W.core P)) n k d t).
 - exact (ArithmeticTypingOffsetModels.substitution_conditions G _ m).
 - eapply transitive;[field hw|apply ArithmeticTypingOffsetModels.amount_input_bound;exact m].
 - exact (ArithmeticTypingOffsetTransport.cutoff G p n D k X mp ltac:(field hw)).
 - exact (scope G _ n t m nf).
Defined.

Definition after_world G P w N H V T n D d I k X t u size (m:derives G (valid (W.core P)))
 (world:derives G (W.world P d I n D k X)) (aux:derives G (models (W.core P) w N H V T))
 (prior:derives G (state (W.core P) w N H V T n t))
 (shift:derives G (off (W.core P) k d t u)) (depth:derives G (Le (Add n d) w))
 (size_room:derives G (Le (invoke Scope [w;B.code w]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound (W.core P))))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound (W.core P)))) :
 derives G (state (W.core P) w N H V T (Add n d) u).
Proof.
 pose proof (and_right _ _ _ world) as hw.
 pose (p:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G _ _ _ _ _ _ _ m hw) as mp.
 eapply after;[exact m|exact aux|field prior|field prior|exact (ArithmeticTypingOffsetTransport.cutoff G p n D k X mp ltac:(field hw))
 |field hw|exact shift|exact depth|exact size_room|exact scope_room|exact normal_room].
Defined.

Definition physical_after G s v w Z (ready:R.ready G s v w Z) root reach N H V T n D d I k X t u
 (P:=W.Parameters (P0.target s) root reach (ArithmeticFusedEnvironmentWidth.limit (P0.bound s)))
 (world:derives G (W.world P d I n D k X))
 (aux:derives G (models (P0.target s) (P0.bound s) N H V T))
 (prior:derives G (state (P0.target s) (P0.bound s) N H V T n t))
 (shift:derives G (off (P0.target s) k d t u)) (depth:derives G (Le (Add n d) (P0.bound s))) :
 derives G (state (P0.target s) (P0.bound s) N H V T (Add n d) u).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started)) as m.
 eapply (after_world G P (P0.bound s) N H V T n D d I k X t u (ArithmeticFusedPhysicalPrices.scope_bound s));
 [exact m|exact world|exact aux|exact prior|exact shift|exact depth| |exact (ArithmeticFusedPhysicalPrices.scope_room G s v w Z ready)
 |exact (ArithmeticFusedPhysicalPrices.normal_room G s v w Z ready)].
 apply ArithmeticScopeCarrier.field_limit;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
End ArithmeticFusedPathAnnotation.
Print Assumptions ArithmeticFusedPathAnnotation.after.
Print Assumptions ArithmeticFusedPathAnnotation.offset_at_world.
Print Assumptions ArithmeticFusedPathAnnotation.physical_after.

(** All declarations of the same captured telescope reenter on a common
    destination table. Each declaration uses its original compact witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticDiscreteOrder
 ArithmeticHereditaryNaturalitySetup ArithmeticModelCarrier ArithmeticFusedLookupScopes ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedPrefixes
 ArithmeticFusedGradedLookup ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSupportedRows
 ArithmeticFusedCapturedReindexRows ArithmeticFusedCapturedReindexRow ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedGradedCaptureBody ArithmeticFusedFutureEnvironmentStep ArithmeticFusedClosureEnvironment ArithmeticFusedClosureClassifiers
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedSpineImages ArithmeticSupportedEnvironmentSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedCapturedSupportedEntries.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation rn:=rename_term.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation L0 s:=(ArithmeticFusedAtomicAppendBudget.budget (bound s)).
Local Abbreviation P0:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation W0:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rawmap s:=(ArithmeticHereditaryNaturalitySetup.mapped (ArithmeticWorkerConstructionSetup.transport (worker s))).
Local Abbreviation envNF:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation sc:=ArithmeticFusedLookupScopes.scope.
Local Abbreviation w1 s v e:=(ArithmeticFusedFutureGuardedWorld.Parameters (target s) (target_depth v) e
 (ArithmeticFusedFutureGuardedWorld.price (W0 s v))).
Local Abbreviation table s v e J:=(ArithmeticFusedFutureGuardedPrefixes.window (w1 s v e) J).
Local Abbreviation dest s v e J S0 k C X F i A:=(ArithmeticSupportedEnvironmentSyntax.witness S0 (table s v e J) (K0 s)
 (L0 s) Zero k C (Succ (depth v)) X Zero (Succ (depth v)) X F i A).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Record capture:=Capture { observer:parameters; source_prefix:ArithmeticTypingOffsetParameters.parameters; owner:setup; stage:frame;
 index:term; count:term; original:term; previous:term; mapped:term; insertion0:term; cutoff:term; destination:term;
 seed:term; grade:term; residual:term; shared:term }.
Definition ren f p:=Capture (rename_parameters f (observer p)) (ArithmeticTypingOffsetParameters.rename_parameters f (source_prefix p))
 (move_setup f (owner p)) (move_frame f (stage p)) (rn f (index p)) (rn f (count p)) (rn f (original p)) (rn f (previous p))
 (rn f (mapped p)) (rn f (insertion0 p)) (rn f (cutoff p)) (rn f (destination p)) (rn f (seed p)) (rn f (grade p))
 (rn f (residual p)) (rn f (shared p)).
Local Abbreviation O p:=(observer p).
Local Abbreviation S0 p:=(source_prefix p).
Local Abbreviation s p:=(owner p).
Local Abbreviation v p:=(stage p).
Local Abbreviation b p:=(L0 (s p)).
Local Abbreviation n p:=(depth (v p)).
Local Abbreviation D p:=(context (v p)).
Local Abbreviation k p:=(count p).
Local Abbreviation C p:=(original p).
Local Abbreviation E p:=(previous p).
Local Abbreviation F p:=(mapped p).
Local Abbreviation X p:=(destination p).
Local Abbreviation K p:=(K0 (s p)).
Local Abbreviation dest0 p i A:=(dest (s p) (v p) (residual p) (shared p) (S0 p) (k p) (C p) (X p) (F p) i A).
Local Abbreviation image0 p:=(ArithmeticFusedSpineImages.images (K p) (k p) (F p)).
Local Abbreviation en p:=(ArithmeticFusedClosureEnvironment.enveloped (O p) (S0 p) (P0 (s p) (v p)) (K p)
 (bound (s p)) (index p) (k p) (C p) (n p) (D p) (E p)).
Inductive field_id:=Old|Slots|World|Lookup|Paid|Table|Credits|Cut|Map|Scope|Normal|Images|Depth|Arity|ImageBound|
 OriginalPrice|LookupScopes.
Definition law p j:=match j with
 | Old=>en p
 | Slots=>ArithmeticFusedCapturedSlots.slots (K p) (interpretation (s p)) (W0 (s p) (v p)) (seed p) (grade p) (n p) (D p) (E p)
 | World=>ArithmeticFusedFutureGuardedWorld.world (W0 (s p) (v p)) one (insertion0 p) (n p) (D p) (cutoff p) (X p)
 | Lookup=>ArithmeticFusedGradedLookup.state (target (s p)) (seed p) (grade p) (Add (n p) one) (X p)
 | Paid=>Le (Add one (residual p)) (remaining (v p))
 | Table=>ArithmeticTypingOffsetSetup.conditions (table (s p) (v p) (residual p) (shared p))
 | Credits=>Le (Succ (index p)) (bound (s p))
 | Cut=>Le (cutoff p) (n p)
 | Map=>rawmap (s p) (cutoff p) (E p) (F p)
 | Scope=>scoped (K p) (Succ (n p)) (k p) (F p)
 | Normal=>envNF (K p) (Succ (n p)) (F p)
 | Images=>image0 p
 | Depth=>Le (Succ (n p)) (b p)
 | Arity=>Le (k p) (b p)
 | ImageBound=>Le (F p) (b p)
 | OriginalPrice=>Le (syntax_bound (O p)) (b p)
 | LookupScopes=>ArithmeticFusedLookupScopes.all (O p) (K p) (k p) (C p)
 end.
Local Ltac residual_table:=unfold ArithmeticFusedFutureGuardedPrefixes.window;
 rewrite ArithmeticTypingOffsetReamount.at_amount_rename;cbn [ArithmeticFusedFutureGuardedWorld.core ArithmeticFusedFutureGuardedWorld.reach];rewrite target_ren;reflexivity.
Lemma table_ren s0 v0 e J f:ArithmeticTypingOffsetParameters.rename_parameters f (table s0 v0 e J)=
 table (move_setup f s0) (move_frame f v0) (rn f e) (rn f J).
Proof. residual_table. Qed.
Lemma law_ren p j f:rename_formula f (law p j)=law (ren f p) j.
Proof. destruct j;unfold law;cbn [observer source_prefix owner stage index count original previous mapped insertion0 cutoff destination seed grade residual shared ren];
 first [rewrite ArithmeticFusedClosureEnvironment.enveloped_ren,ArithmeticFusedCapturedPrefix.target_ren;reflexivity
 |rewrite ArithmeticFusedCapturedSlots.slots_ren,interp_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity
 |rewrite ArithmeticFusedFutureGuardedWorld.world_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity
 |rewrite ArithmeticFusedGradedLookup.state_ren,target_ren;reflexivity
 |rewrite ArithmeticTypingOffsetSetup.conditions_rename,table_ren;reflexivity
 |rewrite ArithmeticHereditaryNaturalitySetup.mapped_rename;reflexivity
 |rewrite scoped_rename;reflexivity|rewrite ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity
 |rewrite ArithmeticFusedSpineImages.images_ren;reflexivity|rewrite ArithmeticFusedLookupScopes.all_ren;reflexivity
 |cbn [rename_formula rename_term];rewrite ?ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity].
Qed.
Lemma dest_ren p i A f:rename_formula f (dest0 p i A)=dest0 (ren f p) (rn f i) (rn f A).
Proof. rewrite ArithmeticSupportedEnvironmentSyntax.witness_rename,table_ren,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Record available G p w Z:=Available { physical:ArithmeticFusedFutureFamilyContext.ready G (s p) (v p) w Z;
 have:forall j,derives G (law p j) }.
Arguments physical {G p w Z} _.
Arguments have {G p w Z} _ _.
Definition transport G H f p w Z (mv:move G H f) (r:available G p w Z):available H (ren f p) (rn f w) (rn f Z).
Proof. constructor;[exact (ArithmeticFusedFutureFamilyContext.transport G H f _ _ w Z mv (physical r))|
 intro j;rewrite <-law_ren;exact (mv _ (have r j))]. Defined.

Definition chosen G p w Z (r:available G p w Z) i A u V
 (bi:derives G (Le (Succ i) (k p))) (lk:derives G (lookup (O p) (C p) i A))
 (ub:derives G (Le u (b p))) (vb:derives G (Le V (b p)))
 (old:derives G (ArithmeticSupportedEnvironmentSyntax.value (S0 p) (P0 (s p) (v p)) (K p) (b p)
 Zero (k p) (C p) (n p) (D p) Zero (n p) (D p) (E p) i A u V)):derives G (dest0 p i A).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (have r Old)))) as old_env.
 pose proof (ArithmeticFusedGradedCaptureBody.initial G _ _ _ _ (physical r)) as ini.
 pose proof (and_left _ _ _ (and_left _ _ _ ini)) as fx.
 assert (room:derives G (ArithmeticFusedRankOneReplaySyntax.room (interpretation (s p)) (K p) (bound (s p)))) by (field fx).
 assert (scope_a:derives G (sc (K p) (k p) A)) by (exact (ArithmeticFusedLookupScopes.use G _ _ _ _ i A (have r LookupScopes) lk)).
 assert (input:derives G (ArithmeticFusedCapturedReindexRow.inputs (worker (s p)) (maps (s p)) (interpretation (s p))
   (bound (s p)) (n p) (k p) (F p) A)).
 { apply and_intro;[exact fx|apply and_intro;[exact (have r Scope)|apply and_intro;[exact (have r Normal)|apply and_intro]]].
   - eapply ArithmeticModelCarrier.original_fact;[field room|exact (original_model _ (K p) ltac:(field room))|
     exact (original_model _ (interpretation (s p)) ltac:(field room))|exact scope_a].
   - apply and_intro;[exact (have r Depth)|apply and_intro;[exact (have r Arity)|apply and_intro;[exact (have r ImageBound)|]]].
     eapply transitive;[|exact (have r OriginalPrice)]. apply ArithmeticDiscreteOrder.reflects.
     exact (ArithmeticCheckerFacts.field_bound G _ _ ArithmeticCheckerProgram.Lookup [C p;i;A] 2 lk). }
 pose proof (ArithmeticFusedCapturedSupportedRows.old_typed G _ _ _ _ (physical r) (S0 p) (k p) (C p) (E p) i A u V ub vb old) as ty.
 pose proof (ArithmeticFusedClosureClassifiers.use G _ _ _ _ _ _ _ _ i A V (and_right _ _ _ (have r Old)) bi lk
   (and_left _ _ _ (and_right _ _ _ old))) as store.
 eapply (ArithmeticFusedCapturedReindexRows.with_pair G (worker (s p)) (maps (s p)) (interpretation (s p))
 (bound (s p)) (index p) (n p) (k p) (E p) (F p) A u V (cutoff p) i (dest0 p i A));
 [exact input|exact (have r Credits)|exact store|field old_env|exact bi|field old|field old|exact (have r Cut)|exact (have r Map)|].
 intros H f mv y B by0 bB gy rB sy sB. rewrite dest_ren.
 pose proof (transport G H f p w Z mv r) as rr. pose (p':=ren f p).
 pose proof (mv _ old_env) as env';rewrite ArithmeticSupportedEnvironmentSyntax.environment_rename in env'.
 pose proof (mv _ (and_left _ _ _ old)) as gu;rewrite get_rename in gu.
 pose proof (mv _ (and_left _ _ _ (and_right _ _ _ old))) as rv;rewrite replaced_rename in rv.
 pose proof (mv _ ty) as ty';rewrite typing_rename,interp_ren in ty'.
 eapply (ArithmeticFusedCapturedSupportedRows.witness H (s p') (v p') (rn f w) (rn f Z) (physical rr)
 (n p') (D p') (insertion0 p') (cutoff p') (X p') (have rr World) (seed p') (grade p') (residual p') (shared p')
 (k p') (C p') (E p') (F p') (rn f i) (rn f A) (rn f u) (rn f V) y B);
 [exact (have rr Slots)|field env'|exact (have rr Normal)|exact gu|exact rv|exact ty'|exact gy|exact rB|
  exact sy|exact sB|exact (have rr Lookup)|exact (have rr Paid)|exact (have rr Table)|exact (have rr Images)|
  exact (mv _ bi)|exact by0|exact bB].
Defined.
Definition selected p i A:=ArithmeticSupportedEnvironmentSyntax.value
 (ArithmeticTypingOffsetParameters.up_parameters 2 (S0 p)) (ArithmeticTypingOffsetParameters.up_parameters 2 (P0 (s p) (v p)))
 (up_parameters 2 (K p)) (up 2 (b p)) Zero (up 2 (k p)) (up 2 (C p)) (up 2 (n p)) (up 2 (D p)) Zero
 (up 2 (n p)) (up 2 (D p)) (up 2 (E p)) (up 2 i) (up 2 A) (Var 1) (Var 0).
Lemma selected_raised p i A:let f:=fun j:nat=>2+j in let p':=ren f p in
 selected p i A=ArithmeticSupportedEnvironmentSyntax.value (S0 p') (P0 (s p') (v p')) (K p') (b p')
 Zero (k p') (C p') (n p') (D p') Zero (n p') (D p') (E p') (up 2 i) (up 2 A) (Var 1) (Var 0).
Proof. cbv zeta;unfold selected,ArithmeticTypingOffsetParameters.up_parameters,up;
 rewrite ArithmeticFusedCapturedPrefix.target_ren,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Definition row G p w Z (r:available G p w Z) i A (bi:derives G (Le (Succ i) (k p)))
 (lk:derives G (lookup (O p) (C p) i A)):derives G (dest0 p i A).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (have r Old)))) as old_env.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries G (O p) (S0 p) (P0 (s p) (v p)) (K p)
 (b p) Zero (k p) (C p) (n p) (D p) Zero (k p) (C p) (n p) (D p) (E p) i A
 (and_right _ _ _ (and_right _ _ _ old_env)) bi lk) as found.
 eapply (eliminate 2 (b p));[|exact found];unfold raise;rewrite dest_ren.
 pose (f:=fun j:nat=>2+j).
 match goal with |-derives ?H _=>assert (mv:move G H f) by (exact (ArithmeticFusedZeroFrameWitnesses.raised 2 (b p) G _)) end.
 eapply (chosen _ (ren f p) (rn f w) (rn f Z) (transport G _ f p w Z mv r)
 (rn f i) (rn f A) (Var 1) (Var 0)).
 - exact (mv _ bi).
 - pose proof (mv _ lk) as ll;rewrite lookup_rename in ll;exact ll.
 - pose proof (ArithmeticClauseAssignments.variable_bound 2 (b p) G 1 ltac:(lia)) as hu;
   unfold up in hu;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in hu;apply under;exact hu.
 - pose proof (ArithmeticClauseAssignments.variable_bound 2 (b p) G 0 ltac:(lia)) as hv;
   unfold up in hv;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in hv;apply under;exact hv.
 - exact (eq_rect _ (derives _) (here _ (selected p i A)) _ (selected_raised p i A)).
Defined.

Definition target_witness p:=ArithmeticSupportedEnvironmentSyntax.witness
 (ArithmeticTypingOffsetParameters.up_parameters 2 (S0 p)) (ArithmeticTypingOffsetParameters.up_parameters 2 (table (s p) (v p) (residual p) (shared p)))
 (up_parameters 2 (K p)) (up 2 (b p)) Zero (up 2 (k p)) (up 2 (C p)) (Succ (up 2 (n p))) (up 2 (X p)) Zero
 (Succ (up 2 (n p))) (up 2 (X p)) (up 2 (F p)) (Var 1) (Var 0).
Lemma target_raised p:target_witness p=dest0 (ren (fun j:nat=>2+j) p) (Var 1) (Var 0).
Proof. unfold target_witness,ArithmeticTypingOffsetParameters.up_parameters,up;
 rewrite table_ren,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Definition environment G p w Z (r:available G p w Z):
 derives G (ArithmeticSupportedEnvironmentSyntax.environment (O p) (S0 p) (table (s p) (v p) (residual p) (shared p)) (K p)
 (b p) Zero (k p) (C p) (Succ (n p)) (X p) Zero (k p) (C p) (Succ (n p)) (X p) (F p)).
Proof.
 apply and_intro;[exact (have r Scope)|apply and_intro;[exact (have r Normal)|]].
 apply introduce,imp_intro,imp_intro.
 pose (f:=fun j:nat=>2+j). match goal with |-derives ?H _=>assert (mv:move G H f) end.
 { intros A0 a0;do 2 apply under;exact (push 2 (syntax_bound (O p)) G _ a0). }
 refine (eq_rect _ (derives _) _ _ (eq_sym (target_raised p))).
 eapply (row _ (ren f p) (rn f w) (rn f Z) (transport G _ f p w Z mv r) (Var 1) (Var 0));[apply under,here|apply here].
Defined.
End ArithmeticFusedCapturedSupportedEntries.
Print Assumptions ArithmeticFusedCapturedSupportedEntries.environment.

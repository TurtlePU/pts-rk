(** Initialize a matched annotation trail from the original sorted declaration
    and its rank-one computation in the concrete physical frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticStructuralCallBounds ArithmeticScopeCarrier
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticJointApplicationBounds ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult ArithmeticRawReplacementProgram
 ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentNodesProgram ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport
 ArithmeticFusedRankOneReplaceBound ArithmeticFusedRetainedCodeBound ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureGuardedQuotation ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureWindow ArithmeticFusedPhysicalPrices
 ArithmeticFusedFutureInsertions ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedPathAnnotation
 ArithmeticFusedAnnotationTrail ArithmeticFusedZeroSelection ArithmeticRelativeModelTelescope ArithmeticSourceModelWitnesses.
Module ArithmeticFusedAnnotationStart.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module T:=ArithmeticFusedAnnotationTrail.ArithmeticFusedAnnotationTrail.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module B:=ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module RT:=ArithmeticRelativeModelTelescope.ArithmeticRelativeModelTelescope.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation placed:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation allowance s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation N s:=(ArithmeticFusedRetainedCodeBound.nodes (target s) (syntax_bound (K s)) (worker_bound (K s)) (bound s)).
Local Abbreviation V0 s:=(ArithmeticFusedRetainedCodeBound.supports (target s) (worker_bound (K s)) (bound s)).
Local Abbreviation size s:=(ArithmeticFusedPhysicalPrices.scope_bound s).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let p:=constr:(and_right _ _ _ H0) in field p].

Definition trail s v root reach u g N0 T0 := T.Parameters (W.Parameters (target s) root reach (allowance s))
 (bound s) (N s) N0 (V0 s) T0 (depth v) (placed Zero (depth v) (context v) u (sort g)) g.

Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z root reach t g i u V:term)
 (ready:R.ready G s v w Z) (window:derives G (Le reach (remaining v)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t (sort g)))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [g;i]))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t (sort g) u V)).
Let started:=R.facts ready R.Started.
Let profile:=R.facts ready R.Profile.
Let m:=ArithmeticFusedFutureWindow.prefix G s v started.
Let replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
 (bound s) (arity v) (domain v) (depth v) (env v)):=ltac:(field started).
Let mk:derives G (conditions (K s)):=ltac:(field (and_left _ _ _ replay)).
Let run:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) (Succ Zero) (depth v) (env v) t u):=
 and_left _ _ _ (and_left _ _ _ (and_right _ _ _ joined)).
Definition input:derives G (ArithmeticFusedRankOneReplaceBound.input (syntax_bound (K s)) (syntax_table (K s))
 (worker_bound (K s)) (worker_table (K s)) (bound s) (depth v) (arity v) (env v) t u).
Proof.
 pose proof (and_left _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w Z ready _ _ typed)) as sc.
 pose proof (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready _ _ 2 typed) as bt.
 pose proof (ArithmeticHereditaryNormal.replace_normal G (K s) (Succ Zero) (depth v) (env v) t u mk run ltac:(field profile)) as nu.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G (K s) (depth v) u mk
 (ArithmeticJointApplicationBounds.worker_field _ _ ArithmeticHereditaryProgram.Replace [Succ Zero;depth v;env v;t;u] 1 run)
 (ArithmeticJointApplicationBounds.worker_field _ _ ArithmeticHereditaryProgram.Replace [Succ Zero;depth v;env v;t;u] 4 run) nu) as su.
 unfold ArithmeticFusedRankOneReplaceBound.input;repeat first [exact (original_model _ _ mk)|exact (worker_model _ _ mk)|
 exact sc|exact su|exact run|exact bt|field replay|field profile|apply and_intro].
Defined.
Definition sort_fits:derives G (Le (sort g) (Q.src_bound (target s))).
Proof.
 apply ArithmeticFusedFutureGuardedQuotation.credit.
 eapply transitive;[exact (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready _ _ 3 typed)|].
 eapply transitive;[|exact (ArithmeticFusedPhysicalPrices.allowance_price G s v w Z ready)].
 apply ArithmeticAdditionCancellation.extend_right.
Defined.
Variable (nt st:term).
Let P:=trail s v root reach u g nt st.
Definition resources (aux:derives G (A.models (target s) (bound s) (N s) nt (V0 s) st)):
 derives G (T.resources P i (size s)).
Proof.
 unfold T.resources;cbn [P trail T.world T.width T.nodes T.nt T.support T.st T.rank T.base W.core W.reach].
 apply and_intro;[exact m|apply and_intro;[exact aux|apply and_intro]].
 - exact (ArithmeticFusedPhysicalPrices.physical_depth G s v w Z ready reach window).
 - apply and_intro;[exact (ArithmeticFusedFutureGuardedLeaves.source_numeral G s v g i started num)|].
   apply and_intro;[exact sort_fits|apply and_intro].
   + apply ArithmeticScopeCarrier.field_limit;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   + exact (and_intro _ _ _ (ArithmeticFusedPhysicalPrices.scope_room G s v w Z ready)
       (ArithmeticFusedPhysicalPrices.normal_room G s v w Z ready)).
Defined.
Definition literal (aux:derives G (A.models (target s) (bound s) (N s) nt (V0 s) st))
 (shape:derives G (A.shape (bound s) (N s) nt (V0 s) st u)):
 derives G (A.state (target s) (bound s) (N s) nt (V0 s) st (depth v) u).
Proof.
 pose proof (ArithmeticFusedFutureGuardedQuotation.low_normal G s v t (sort g) u V started ltac:(field profile) joined) as nf.
 assert (bu:derives G (Le u (B.code (bound s)))).
 { eapply (B.price G (syntax_bound (K s)) (syntax_table (K s)) (N s) nt (V0 s) st).
   - apply and_intro;[exact (original_model _ _ mk)|apply and_intro;field aux].
   - field input.
   - exact (and_right _ _ _ shape).
   - exact (and_left _ _ _ shape).
   - field input. }
 exact (and_intro _ _ _ nf (and_intro _ _ _ shape bu)).
Defined.
Definition initial (aux:derives G (A.models (target s) (bound s) (N s) nt (V0 s) st))
 (shape:derives G (A.shape (bound s) (N s) nt (V0 s) st u)):
 derives G (T.value P Zero (depth v) (context v)).
Proof.
 pose proof (ArithmeticFusedFutureGuardedLeaves.context_scope G s v started) as cx.
 pose proof (literal aux shape) as state0. pose proof (and_left _ _ _ state0) as nf.
 apply and_intro;[apply symmetry,arithmetic,addition_zero|apply and_intro;[exact cx|]].
 apply (T.pack G P _ _ _ u);apply and_intro.
 - exact state0.
 - apply H.identity,H.node_bound.
   + apply zero.
   + eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
     eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [depth v;context v] 0 cx)|].
     eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ m)|].
     eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
     unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick.
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [depth v;context v] 1 cx)|].
     eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ m)|].
     eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
     unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick.
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [depth v;u] 1 nf)|].
     eapply transitive;[exact (ArithmeticTypingOffsetModels.source_context_bound _ _ m)|].
     eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
     unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick.
   + eapply transitive;[exact sort_fits|]. eapply transitive;[exact (ArithmeticTypingOffsetModels.source_context_bound _ _ m)|].
     eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
     unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick.
Defined.
End Physical.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Definition requests S R W N V L := [
 RT.Relative ArithmeticRawReplacementProgram.program W R (Succ S);
 RT.Relative ArithmeticTermNodesProgram.program (up 1 N) Zero Zero;
 RT.Relative ArithmeticEnvironmentNodesProgram.program (up 2 L) (Var 0) (Succ (up 2 N));
 RT.Relative ArithmeticWorkerBodySortSupport.program (up 3 V) Zero Zero;
 RT.Relative (ArithmeticEnvironmentInvariantProgram.program Context) (up 4 V) (Var 0) (Succ (up 4 V));
 RT.Relative (ArithmeticEnvironmentInvariantProgram.program Scope) (up 5 W) (up 5 R) (Succ (up 5 S))].
Local Lemma and_ren f a b : rename_formula f (And a b)=And (rename_formula f a) (rename_formula f b). Proof. reflexivity. Qed.
Local Ltac table i src :=
 let p:=fresh in pose proof src as p;unfold requests in p;
 let rec peel k:=lazymatch k with O=>idtac|Datatypes.S ?j=>apply and_right in p;peel j end in peel i;apply and_left in p;
 unfold ArithmeticQuantifierBlocks.raise in p;
 rewrite and_ren,RT.certificate_rename in p;
 apply and_right in p;
 cbn [List.length RT.map_request] in p;
 unfold shift_term,ArithmeticClauseFormula.up in p;
 repeat first [rewrite ArithmeticEquality.rename_term_comp in p|progress cbn [rename_term] in p];
 exact p.
Definition with_models G S R W N V L X
 (step:forall J f (p:nat->term),move G J f->
  derives J (ArithmeticRawReplacementProgram.model (rn f W) (rn f R) (Succ (rn f S)) (p 0) (Succ (rn f W)))->
  derives J (ArithmeticTermNodesProgram.model (rn f N) (p 1))->
  derives J (ArithmeticEnvironmentNodesProgram.model (rn f L) (rn f N) (p 1) (p 2))->
  derives J (ArithmeticWorkerBodySortSupport.model (rn f V) (p 3))->
  derives J (ArithmeticEnvironmentInvariantProgram.model Context (rn f V) (p 3) (Succ (rn f V)) (p 4) (Succ (rn f V)))->
  derives J (ArithmeticEnvironmentInvariantProgram.model Scope (rn f W) (rn f R) (Succ (rn f S)) (p 5) (Succ (rn f W)))->
  derives J (rename_formula f X)) : derives G X.
Proof.
 pose (qs:=requests S R W N V L).
 eapply (RT.eliminate qs G X);[|apply RT.construct].
 pose proof (RT.certify qs G) as models;unfold qs in models.
 pose (p:=fun i:nat=>match i with 0=>Var 5|1=>Var 4|2=>Var 3|3=>Var 2|4=>Var 1|_=>Var 0 end).
 apply (step _ (fun i=>6+i) p).
 - intros F d;exact (RT.push qs G F d).
 - table 0 models.
 - table 1 models.
 - table 2 models.
 - table 3 models.
 - table 4 models.
 - table 5 models.
Defined.

(** The caller can use the same two fixed shape tables through a bounded
    path induction. The resulting conclusion contains no new graph. *)
Definition construct_state G s v w Z root reach t g i u V answer
 (ready:R.ready G s v w Z) (window:derives G (Le reach (remaining v)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t (sort g)))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [g;i]))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t (sort g) u V))
 (use:forall J f nt st,move G J f->
   let P:=trail (move_setup f s) (move_frame f v) (rn f root) (rn f reach) (rn f u) (rn f g) nt st in
   derives J (T.resources P (rn f i) (size (move_setup f s)))->
   derives J (A.state (W.core (T.world P)) (T.width P) (T.nodes P) (T.nt P) (T.support P) (T.st P)
                    (rn f (depth v)) (rn f u))->
   derives J (T.value P Zero (rn f (depth v)) (rn f (context v)))->
   derives J (rename_formula f answer)) : derives G answer.
Proof.
 eapply (with_models G (syntax_bound (K s)) (syntax_table (K s)) (worker_bound (K s)) (N s) (V0 s)
  (B.count_lists (worker_bound (K s)) (bound s)) answer);intros J f q mv raw node lists sup entries scopes.
 pose (s':=move_setup f s);pose (v':=move_frame f v).
 pose proof (R.transport G J f s v w Z mv ready) as rd.
 assert (nc:rn f (N s)=N s') by (rewrite ArithmeticFusedRetainedCodeBound.nodes_rename,target_ren;reflexivity).
 assert (vc:rn f (V0 s)=V0 s') by (rewrite ArithmeticFusedRetainedCodeBound.supports_rename,target_ren;reflexivity).
 rewrite nc in node,lists;rewrite vc in sup,entries;rewrite B.lists_rename in lists.
 assert (ax:derives J (A.models (target s') (bound s') (N s') (q 1) (V0 s') (q 3))).
 { apply and_intro;[exact node|apply and_intro;[apply ArithmeticDigitBounds.extend_left|]].
   apply and_intro;[exact sup|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (mv _ typed) as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,class_ren,ArithmeticArgumentPruning.unary_rename in tt.
 pose proof (mv _ joined) as hh;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in hh.
 pose proof (mv _ num) as nn;rewrite fact_rename in nn;cbn [map rename_term] in nn.
 change (derives J (fact (syntax_table (rename_parameters f (classifier s)))
   (Succ (syntax_bound (rename_parameters f (classifier s)))) Natural [rn f g;rn f i])) in nn.
 rewrite class_ren in nn.
 pose proof (input J s' v' (rn f w) (rn f Z) (rn f t) (rn f g) (rn f u) (rn f V) rd tt hh) as begin_shape.
 pose proof (ArithmeticFusedRankOneReplaceBound.shape_from_models J
  (syntax_bound (K s')) (syntax_table (K s')) (worker_bound (K s')) (worker_table (K s')) (bound s')
  (depth v') (arity v') (env v') (rn f t) (rn f u) (q 0) (N s') (q 1) (q 2) (V0 s') (q 3) (q 4) (q 5)
  begin_shape raw node lists sup entries scopes (ArithmeticAdditionCancellation.extend_right _ _ _)
  (ArithmeticAdditionCancellation.extend_right _ _ _)) as shape.
 apply (use J f (q 1) (q 3) mv).
 - exact (resources J s' v' (rn f w) (rn f Z) (rn f root) (rn f reach) (rn f t) (rn f g) (rn f i)
     (rn f u) rd (mv _ window) tt nn (q 1) (q 3) ax).
 - eapply (literal J s' v' (rn f w) (rn f Z) (rn f t) (rn f g) (rn f u) (rn f V) rd tt hh (q 1) (q 3) ax).
   apply and_intro;[exact (and_right _ _ _ shape)|exact (and_left _ _ _ shape)].
 - eapply (initial J s' v' (rn f w) (rn f Z) (rn f root) (rn f reach) (rn f t) (rn f g) (rn f u)
     (rn f V) rd tt hh (q 1) (q 3) ax).
   apply and_intro;[exact (and_right _ _ _ shape)|exact (and_left _ _ _ shape)].
Defined.
Definition construct G s v w Z root reach t g i u V answer
 (ready:R.ready G s v w Z) (window:derives G (Le reach (remaining v)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t (sort g)))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [g;i]))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t (sort g) u V))
 (use:forall J f nt st,move G J f->
   let P:=trail (move_setup f s) (move_frame f v) (rn f root) (rn f reach) (rn f u) (rn f g) nt st in
   derives J (T.resources P (rn f i) (size (move_setup f s)))->
   derives J (T.value P Zero (rn f (depth v)) (rn f (context v)))->
   derives J (rename_formula f answer)) : derives G answer.
Proof.
 eapply (construct_state G s v w Z root reach t g i u V answer ready window typed num joined).
 intros J f nt st mv P res _ initial0;exact (use J f nt st mv res initial0).
Defined.
End ArithmeticFusedAnnotationStart.
Print Assumptions ArithmeticFusedAnnotationStart.resources.
Print Assumptions ArithmeticFusedAnnotationStart.initial.
Print Assumptions ArithmeticFusedAnnotationStart.construct_state.
Print Assumptions ArithmeticFusedAnnotationStart.construct.



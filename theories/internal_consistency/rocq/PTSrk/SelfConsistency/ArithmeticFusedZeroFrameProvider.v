(** A full bounded binder transition is available below every finite
    witness scope. Its inputs are the source judgments and recursive domain
    value, its fixed premises are initial models, Wf facts and budgets. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetCarrier ArithmeticTypedModelSyntax ArithmeticTypedReplacementSyntax ArithmeticTypingOffsetParameters ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions
 ArithmeticJointWorkerReserve ArithmeticJointWorkerStorage ArithmeticFiniteSetActions ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax
 ArithmeticFusedTerminalEnvironment ArithmeticFusedOffsetObserver ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroFrameAllocation ArithmeticFusedZeroFrameAdvance
 ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameOpening ArithmeticFusedZeroFrameRules ArithmeticFusedZeroFrameWitnesses ArithmeticSupportedPrefixCapacity.
Module ArithmeticFusedZeroFrameProvider.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Definition at_frame G F:=forall v k C A X AX a av C' t T,derives G (state F v k C)->
 derives G (typing (origin F) k C A (unary TSort a))->derives G (typing (origin F) (Succ k) C' t T)->
 derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k A)->
 derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) a av)->
 derives G (ArithmeticFusedZeroFrameOpening.declaration F v k C A a X AX)->
 derives G (ArithmeticFusedZeroFrameLift.lifted F k C A (v 12) (v 13) (v 14) X).
Definition provider G F:=forall K f,move G K f->at_frame K (rename_family f F).
Lemma compose_family f g F:rename_family g (rename_family f F)=rename_family (fun i=>g (f i)) F.
Proof. unfold rename_family;rewrite map_compose;apply map_ext;intro t;apply ArithmeticEquality.rename_term_comp. Qed.
Definition compose G K H f g (m:move G K f) (l:move K H g):move G H (fun i=>g (f i)).
Proof. intros X D;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (l _ (m _ D)). Defined.
Definition next G K f (m:move G K f) F (P:provider G F):provider K (rename_family f F).
Proof. intros H g l;rewrite compose_family;exact (P _ _ (compose _ _ _ _ _ m l)). Defined.
Definition source_offset (a:nat->term):=ArithmeticSupportedLiftNumerics.selected (a 9) (a 10) (a 11) (a 2)
 (ArithmeticJointWorkerReserve.helper_limit (a 0) (a 1) (a 2) (a 2))
 (ArithmeticJointWorkerReserve.data_limit (a 1) (a 2)) (fun i=>a (24+i)).
Definition target_offset (a:nat->term):=ArithmeticSupportedLiftNumerics.selected (a 12) (a 13) (a 14) (a 2)
 (ArithmeticJointWorkerReserve.helper_limit (a 0) (a 1) (a 2) (a 2))
 (ArithmeticJointWorkerReserve.data_limit (a 1) (a 2)) (fun i=>a (48+i)).
Definition layout O S (a:nat->term):=Family O S (ArithmeticTypedModelSyntax.instance (a 15) (a 16) (a 17) (a 18) (a 19))
 (ArithmeticFusedOffsetObserver.observer (target_offset a) (a 20) (a 21)) (source_offset a) (target_offset a)
 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8).
Lemma offset_ren (a:nat->term) f:ArithmeticTypingOffsetParameters.rename_parameters f (source_offset a)=source_offset (fun i=>rename_term f (a i)).
Proof. unfold source_offset;rewrite ArithmeticSupportedLiftActions.selected_rename,ArithmeticSupportedLiftActions.helper_limit_rename,
 ArithmeticSupportedLiftActions.data_limit_rename;reflexivity. Qed.
Lemma target_ren (a:nat->term) f:ArithmeticTypingOffsetParameters.rename_parameters f (target_offset a)=target_offset (fun i=>rename_term f (a i)).
Proof. unfold target_offset;rewrite ArithmeticSupportedLiftActions.selected_rename,ArithmeticSupportedLiftActions.helper_limit_rename,
 ArithmeticSupportedLiftActions.data_limit_rename;reflexivity. Qed.
Lemma layout_ren O S a f:rename_family f (layout O S a)=layout (rename_parameters f O) (rename_parameters f S) (fun i=>rename_term f (a i)).
Proof. unfold layout,rename_family,map_family;cbn [origin classes terminal destination source_prefix target_prefix base logarithm depth entry_size source_scope source_context target_scope target_context box].
 fold (rename_parameters f O) (rename_parameters f S).
 fold (rename_parameters f (ArithmeticTypedModelSyntax.instance (a 15) (a 16) (a 17) (a 18) (a 19))).
 fold (rename_parameters f (ArithmeticFusedOffsetObserver.observer (target_offset a) (a 20) (a 21))).
 fold (ArithmeticTypingOffsetParameters.rename_parameters f (source_offset a)) (ArithmeticTypingOffsetParameters.rename_parameters f (target_offset a)).
 rewrite ArithmeticTypedModelSyntax.instance_rename,ArithmeticFusedOffsetObserver.observer_rename,offset_ren,target_ren;reflexivity. Qed.
Definition storage (a:nat->term):=ArithmeticJointWorkerStorage.reserved (a 0) (a 1) (a 2).
Lemma storage_ren a f:rename_term f (storage a)=storage (fun i=>rename_term f (a i)).
Proof. unfold storage,ArithmeticJointWorkerStorage.reserved,ArithmeticJointWorkerStorage.ceiling,ArithmeticFiniteSetActions.capacity;
 cbn [rename_term];rewrite ArithmeticSupportedLiftActions.helper_limit_rename,ArithmeticSupportedLiftActions.data_limit_rename;reflexivity. Qed.
Lemma seed_ren B b h f:rename_term f (ArithmeticFusedTerminalEnvironment.seed B b h)=ArithmeticFusedTerminalEnvironment.seed (rename_term f B) (rename_term f b) (rename_term f h).
Proof. unfold ArithmeticFusedTerminalEnvironment.seed;cbn [rename_term];rewrite ArithmeticSupportedLiftActions.helper_limit_rename,ArithmeticSupportedLiftActions.data_limit_rename;reflexivity. Qed.
Inductive input:=LogFloor|SourceBase|SourceData|OldSyntax|OldScope|OldNormal|TerminalFloor|SourceWf|TargetWf|ChildWf|HelpersBox|DataBox|DepthBox|TablesBox.
(** The same finite binder provider works at independently reserved prefix
    tables. Its numerical premises do not assume any child computation. *)
Definition needs_covered F W i:=match i with
 |LogFloor=>Le (ArithmeticTreeCodes.numeral 5) (logarithm F)
 |SourceBase=>Le (ArithmeticTypingOffsetParameters.src_bound (source_prefix F)) (base F)
 |SourceData=>Le (ArithmeticTypingOffsetParameters.src_bound (source_prefix F)) (entry_size F)
 |OldSyntax=>Le (syntax_bound (origin F)) (ArithmeticTypingOffsetParameters.src_bound (source_prefix F))
 |OldScope=>Le (ArithmeticScopeCarrier.scope_limit (normal_bound (origin F))) (ArithmeticTypingOffsetParameters.src_bound (source_prefix F))
 |OldNormal=>Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound (origin F)))) (ArithmeticTypingOffsetParameters.src_bound (source_prefix F))
 |TerminalFloor=>Le (ArithmeticFusedTerminalEnvironment.seed (base F) (logarithm F) (depth F)) W
 |SourceWf=>ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux (source_prefix F))
  (Succ (ArithmeticTypingOffsetParameters.src_bound (source_prefix F))) ArithmeticNormalizedProgram.Wf [source_scope F;source_context F]
 |TargetWf=>fact (ArithmeticTypingOffsetParameters.scope_table (target_prefix F))
  (Succ (ArithmeticTypingOffsetParameters.scope_bound (target_prefix F))) Context [target_scope F;target_context F]
 |ChildWf=>Le (ArithmeticFusedZeroFrameAdvance.wflimit F) (normal_bound (destination F))
 |HelpersBox=>Le (helpers F) (box F)|DataBox=>Le (data F) (box F)|DepthBox=>Le (depth F) (box F)
 |TablesBox=>Le (ArithmeticJointWorkerStorage.reserved (base F) (logarithm F) (depth F)) (box F) end.
Lemma needs_covered_ren F W i f:rename_formula f (needs_covered F W i)=needs_covered (rename_family f F) (rename_term f W) i.
Proof. destruct i;cbn [needs_covered rename_formula].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity.
 - rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity.
 - rewrite seed_ren;reflexivity.
 - rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity.
 - rewrite fact_rename;reflexivity.
 - rewrite ArithmeticFusedZeroFrameOpening.wf_ren;reflexivity.
 - rewrite helpers_rename;reflexivity.
 - rewrite data_rename;reflexivity.
 - reflexivity.
 - unfold ArithmeticJointWorkerStorage.reserved,ArithmeticJointWorkerStorage.ceiling,ArithmeticFiniteSetActions.capacity;
   cbn [rename_term];rewrite ArithmeticSupportedLiftActions.helper_limit_rename,ArithmeticSupportedLiftActions.data_limit_rename;reflexivity.
Qed.
Definition local_covered G F W R V J I
 (ET:terminal F=ArithmeticTypedModelSyntax.instance W R V J I)
 (OB:normal_bound (destination F)=ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F))
 (OT:normal_table (destination F)=ArithmeticTypingOffsetParameters.out_aux (target_prefix F))
 (M:ready G F) (H:forall i,derives G (needs_covered F W i))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity (source_prefix F) (depth F) (helpers F) (data F)))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity (target_prefix F) (depth F) (helpers F) (data F))):at_frame G F.
Proof.
 destruct F as [O S N Q P P0 B b h R0 k0 C0 n0 D0 cap].
 cbn [terminal] in ET;subst N.
 intros v k C A X AX g gv C' t T parent domain child normal grade out.
 pose proof (ArithmeticFusedZeroFrameAllocation.allocate_covered G O S Q P P0 B b h R0 k0 C0 n0 D0 cap
 W R V J I v k C A X AX g gv C' t T M OB OT CP CQ parent domain child normal grade out
 (H LogFloor) (H SourceBase) (H SourceData) (H OldSyntax) (H OldScope) (H OldNormal) (H TerminalFloor) (H SourceWf) (H TargetWf)) as package.
 exact (ArithmeticFusedZeroFrameOpening.open G _ v k C A X AX g gv M parent out
 (ArithmeticFusedZeroFrameRules.target G _ Natural [g;gv] M grade) (H ChildWf) (H HelpersBox) (H DataBox) (H DepthBox)
 (ArithmeticJointWorkerStorage.reserved B b h) package (H TablesBox)).
Defined.
Definition construct_covered G F W R V J I
 (ET:terminal F=ArithmeticTypedModelSyntax.instance W R V J I)
 (OB:normal_bound (destination F)=ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F))
 (OT:normal_table (destination F)=ArithmeticTypingOffsetParameters.out_aux (target_prefix F))
 (M:ready G F) (H:forall i,derives G (needs_covered F W i))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity (source_prefix F) (depth F) (helpers F) (data F)))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity (target_prefix F) (depth F) (helpers F) (data F))):provider G F.
Proof.
 intros K f mv.
 eapply (local_covered K (rename_family f F) (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f J) (rename_term f I)).
 - change (rename_parameters f (terminal F)=ArithmeticTypedModelSyntax.instance (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f J) (rename_term f I)).
   rewrite ET,ArithmeticTypedModelSyntax.instance_rename;reflexivity.
 - change (rename_term f (normal_bound (destination F))=rename_term f (ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F)));rewrite OB;reflexivity.
 - change (rename_term f (normal_table (destination F))=rename_term f (ArithmeticTypingOffsetParameters.out_aux (target_prefix F)));rewrite OT;reflexivity.
 - exact (ready_at G K f mv F M).
 - intro i;rewrite <-needs_covered_ren;exact (mv _ (H i)).
 - pose proof (mv _ CP) as cp;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren,helpers_rename,data_rename in cp;exact cp.
 - pose proof (mv _ CQ) as cq;rewrite ArithmeticSupportedPrefixCapacity.capacity_ren,helpers_rename,data_rename in cq;exact cq.
Defined.
Definition needs O S (a:nat->term) i:=let F:=layout O S a in match i with
 |LogFloor=>Le (ArithmeticTreeCodes.numeral 5) (a 1)|SourceBase=>Le (a 9) (a 0)|SourceData=>Le (a 9) (a 3)
 |OldSyntax=>Le (syntax_bound O) (a 9)|OldScope=>Le (ArithmeticScopeCarrier.scope_limit (normal_bound O)) (a 9)
 |OldNormal=>Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound O))) (a 9)
 |TerminalFloor=>Le (ArithmeticFusedTerminalEnvironment.seed (a 0) (a 1) (a 2)) (a 15)
 |SourceWf=>ArithmeticNormalizedFacts.fact (a 11) (Succ (a 9)) ArithmeticNormalizedProgram.Wf [a 4;a 5]
 |TargetWf=>ArithmeticNormalizedFacts.fact (a 14) (Succ (a 12)) ArithmeticNormalizedProgram.Wf [a 6;a 7]
 |ChildWf=>Le (ArithmeticFusedZeroFrameAdvance.wflimit F) (normal_bound (destination F))
 |HelpersBox=>Le (helpers F) (box F)|DataBox=>Le (data F) (box F)|DepthBox=>Le (depth F) (box F)
 |TablesBox=>Le (storage a) (box F) end.
Lemma dest_normal F f:rename_term f (normal_bound (destination F))=normal_bound (destination (rename_family f F)).
Proof. reflexivity. Qed.
Lemma needs_ren O S a i f:rename_formula f (needs O S a i)=needs (rename_parameters f O) (rename_parameters f S) (fun j=>rename_term f (a j)) i.
Proof. destruct i;cbn [needs rename_formula].
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity.
 - rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity.
 - rewrite seed_ren;reflexivity.
 - rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity.
 - rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity.
 - rewrite ArithmeticFusedZeroFrameOpening.wf_ren,(dest_normal (layout O S a)),layout_ren;reflexivity.
 - rewrite helpers_rename,layout_ren;reflexivity.
 - rewrite data_rename,layout_ren;reflexivity.
 - reflexivity.
 - rewrite storage_ren;reflexivity.
Qed.
Definition supplied G O S a:=forall i,derives G (needs O S a i).
(** Only the target root scope is used by the binder extension. *)
Definition needs_scoped O S a i:=match i with
 |TargetWf=>fact (ArithmeticTypingOffsetParameters.scope_table (target_offset a))
   (Succ (ArithmeticTypingOffsetParameters.scope_bound (target_offset a))) Context [a 6;a 7]
 |_=>needs O S a i end.
Lemma needs_scoped_ren O S a i f:rename_formula f (needs_scoped O S a i)=
 needs_scoped (rename_parameters f O) (rename_parameters f S) (fun j=>rename_term f (a j)) i.
Proof.
 destruct i;try apply needs_ren.
 unfold needs_scoped;rewrite fact_rename,<-target_ren;reflexivity.
Qed.
Definition supplied_scoped G O S a:=forall i,derives G (needs_scoped O S a i).
Definition scope_inputs G O S a (M:ready G (layout O S a)) (H:supplied G O S a):supplied_scoped G O S a.
Proof.
 intro i;destruct i;try apply H.
 exact (ArithmeticTypingOffsetCarrier.wf_scope G (target_offset a) (a 6) (a 7) (M target_offsets) (H TargetWf)).
Defined.
Definition local_scoped G O S a (M:ready G (layout O S a)) (H:supplied_scoped G O S a):at_frame G (layout O S a).
Proof.
 eapply (local_covered G (layout O S a) (a 15) (a 16) (a 17) (a 18) (a 19));
 [reflexivity|reflexivity|reflexivity|exact M| |apply ArithmeticSupportedPrefixCapacity.selected|apply ArithmeticSupportedPrefixCapacity.selected].
 intro i;replace (needs_covered (layout O S a) (a 15) i) with (needs_scoped O S a i);
 [exact (H i)|destruct i;reflexivity].
Defined.
Definition local G O S a (M:ready G (layout O S a)) (H:supplied G O S a):at_frame G (layout O S a).
Proof. exact (local_scoped G O S a M (scope_inputs G O S a M H)). Defined.
Definition construct G O S a (M:ready G (layout O S a)) (H:supplied G O S a):provider G (layout O S a).
Proof.
 intros K f map. pose proof (ready_at G K f map (layout O S a) M) as R;rewrite layout_ren in R|-*.
 apply local;[exact R|intro i;rewrite <-needs_ren;apply map,H].
Defined.
Definition construct_scoped G O S a (M:ready G (layout O S a)) (H:supplied_scoped G O S a):provider G (layout O S a).
Proof.
 intros K f map. pose proof (ready_at G K f map (layout O S a) M) as R;rewrite layout_ren in R|-*.
 apply local_scoped;[exact R|intro i;rewrite <-needs_scoped_ren;apply map,H].
Defined.
End ArithmeticFusedZeroFrameProvider.
Print Assumptions ArithmeticFusedZeroFrameProvider.next.
Print Assumptions ArithmeticFusedZeroFrameProvider.construct.
Print Assumptions ArithmeticFusedZeroFrameProvider.construct_scoped.

Print Assumptions ArithmeticFusedZeroFrameProvider.construct_covered.

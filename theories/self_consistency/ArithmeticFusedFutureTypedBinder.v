(** Open the actual bounded binder allocation for a typing induction. The
    original child judgment pays for the next physical tick; the returned
    four tables and shifted environment are the witnesses used by the child. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticJointFrameSyntax ArithmeticJointWorkerStorage ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticSupportedLiftInstances ArithmeticSupportedLiftActions ArithmeticSupportedLiftModelResult ArithmeticSupportedLiftResult
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderReturn ArithmeticFusedFuturePhysicalBinder ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureComputedEntry ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureLiftedBudget ArithmeticFusedFuturePhysicalChild ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder.
Module ArithmeticFusedFutureTypedBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation norm s op xs:=(fact (ArithmeticFusedFutureFrameEntries.src_normal s)(Succ(ArithmeticFusedFutureBinderChoice.source(ArithmeticFusedFutureFrameEntries.origin s)))(ArithmeticNormalizedProgram.slot op) xs).
Local Ltac field H:=first [exact H|exact(and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition reserve s:=ArithmeticJointWorkerStorage.reserved (ArithmeticFusedFutureBinderChoice.base(ArithmeticFusedFutureFrameEntries.origin s)(ArithmeticFusedFutureFrameEntries.worker s))
 (ArithmeticFusedFutureBinderChoice.logarithm(ArithmeticFusedFutureFrameEntries.worker s)(ArithmeticFusedFutureFrameEntries.original_ctx s)(ArithmeticFusedFutureFrameEntries.original_target s))(ArithmeticFusedFutureFrameEntries.duration s).
Definition next_storage s v:=ArithmeticJointWorkerData.next_data (ArithmeticFusedFutureFrameEntries.physical s)(ArithmeticFusedFutureFrameEntries.clock v)(ArithmeticFusedFutureFrameEntries.cost v).
Lemma next_storage_ren s v f:rn f(next_storage s v)=next_storage (ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v).
Proof. apply ArithmeticJointWorkerDataGuards.next_data_rename. Qed.
Definition joint s v A Y a:=
 ArithmeticJointFrameSyntax.frame (ArithmeticFusedFutureFrameEntries.source s)(ArithmeticFusedFutureFrameEntries.target s)(ArithmeticFusedFutureBinderReturn.worker s v a)
 (ArithmeticFusedFutureBinderChoice.base(ArithmeticFusedFutureFrameEntries.origin s)(ArithmeticFusedFutureFrameEntries.worker s))
 (ArithmeticFusedFutureBinderChoice.logarithm(ArithmeticFusedFutureFrameEntries.worker s)(ArithmeticFusedFutureFrameEntries.original_ctx s)(ArithmeticFusedFutureFrameEntries.original_target s))(ArithmeticFusedFutureFrameEntries.duration s)
 (Succ(ArithmeticFusedFutureFrameEntries.tick v))(ArithmeticJointWorkerData.logarithm(ArithmeticFusedFutureFrameEntries.clock v))
 (ArithmeticJointWorkerData.next_data(ArithmeticFusedFutureFrameEntries.physical s)(ArithmeticFusedFutureFrameEntries.clock v)(ArithmeticFusedFutureFrameEntries.cost v))
 (ArithmeticFusedFutureFrameEntries.source_depth v)(ArithmeticFusedFutureFrameEntries.original_ctx s)(ArithmeticFusedFutureFrameEntries.target_depth v)(ArithmeticFusedFutureFrameEntries.original_target s)
 (Succ(ArithmeticFusedFutureFrameEntries.passed v))(Succ(ArithmeticFusedFutureFrameEntries.arity v))(binary GExtend (ArithmeticFusedFutureFrameEntries.domain v) A)
 (Succ(ArithmeticFusedFutureFrameEntries.depth v))(binary GExtend (ArithmeticFusedFutureFrameEntries.context v) Y).
Section Mode.
Variable retained:bool.
Definition shifted_for s v A Y a H0:=(ArithmeticSupportedLiftResult.point_for retained) (ArithmeticFusedFutureFrameEntries.classifier s)(ArithmeticFusedFutureFrameEntries.source s)(ArithmeticFusedFutureFrameEntries.target s)(ArithmeticFusedFutureBinderReturn.worker s v a)
 (ArithmeticJointWorkerData.next_data(ArithmeticFusedFutureFrameEntries.physical s)(ArithmeticFusedFutureFrameEntries.clock v)(ArithmeticFusedFutureFrameEntries.cost v))(Succ Zero)
 (ArithmeticFusedFutureFrameEntries.source_depth v)(ArithmeticFusedFutureFrameEntries.original_ctx s)(ArithmeticFusedFutureFrameEntries.target_depth v)(ArithmeticFusedFutureFrameEntries.original_target s)(ArithmeticFusedFutureFrameEntries.passed v)(ArithmeticFusedFutureFrameEntries.arity v)(ArithmeticFusedFutureFrameEntries.domain v)(ArithmeticFusedFutureFrameEntries.depth v)(ArithmeticFusedFutureFrameEntries.context v) A Y (ArithmeticFusedFutureFrameEntries.env v) H0.
Lemma worker_ren s v a f:rename_parameters f (ArithmeticFusedFutureBinderReturn.worker s v a)=ArithmeticFusedFutureBinderReturn.worker (ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(fun i=>rn f (a i)).
Proof. apply ArithmeticSupportedLiftActions.output_rename. Qed.
Lemma joint_ren s v A Y a f:rename_formula f (joint s v A Y a)=joint (ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(rn f A)(rn f Y)(fun i=>rn f(a i)).
Proof. unfold joint.
 rewrite ArithmeticJointFrameSyntax.frame_rename,worker_ren,ArithmeticFusedFutureFrameEntries.source_ren,ArithmeticFusedFutureFrameEntries.target_ren,ArithmeticFusedFutureBinderChoice.base_ren,ArithmeticFusedFutureBinderChoice.log_ren,
 ArithmeticJointWorkerData.logarithm_rename,ArithmeticJointWorkerDataGuards.next_data_rename;reflexivity. Qed.
Lemma shifted_ren_for s v A Y a H0 f:rename_formula f (shifted_for s v A Y a H0)=shifted_for (ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(rn f A)(rn f Y)(fun i=>rn f(a i))(rn f H0).
Proof. unfold shifted_for;rewrite (ArithmeticSupportedLiftResult.point_rename_for retained),worker_ren,ArithmeticFusedFutureFrameEntries.class_ren,ArithmeticFusedFutureFrameEntries.source_ren,ArithmeticFusedFutureFrameEntries.target_ren,ArithmeticJointWorkerDataGuards.next_data_rename;reflexivity. Qed.
Lemma normal_comp P f g:rename_parameters g (rename_parameters f P)=rename_parameters (fun i=>g(f i)) P.
Proof. unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply rename_term_comp. Qed.
Lemma prefix_comp P f g:ArithmeticTypingOffsetParameters.rename_parameters g (ArithmeticTypingOffsetParameters.rename_parameters f P)=ArithmeticTypingOffsetParameters.rename_parameters (fun i=>g(f i)) P.
Proof. unfold ArithmeticTypingOffsetParameters.rename_parameters;rewrite ArithmeticTypingOffsetParameters.map_parameters_compose;apply ArithmeticTypingOffsetParameters.map_parameters_ext;intro x;apply rename_term_comp. Qed.
Lemma worker_comp s v a f g:
 ArithmeticFusedFutureBinderReturn.worker (ArithmeticFusedFutureFrameEntries.move_setup g (ArithmeticFusedFutureFrameEntries.move_setup f s))
 (ArithmeticFusedFutureFrameEntries.move_frame g (ArithmeticFusedFutureFrameEntries.move_frame f v)) a=
 ArithmeticFusedFutureBinderReturn.worker (ArithmeticFusedFutureFrameEntries.move_setup (fun i=>g(f i)) s)(ArithmeticFusedFutureFrameEntries.move_frame (fun i=>g(f i)) v) a.
Proof.
 change (ArithmeticSupportedLiftInstances.output (rename_parameters g (rename_parameters f (ArithmeticFusedFutureFrameEntries.physical s)))
 (rn g (rn f (ArithmeticFusedFutureFrameEntries.clock v))) (rn g (rn f (ArithmeticFusedFutureFrameEntries.cost v))) a=
 ArithmeticSupportedLiftInstances.output (rename_parameters (fun i=>g(f i)) (ArithmeticFusedFutureFrameEntries.physical s))
 (rn (fun i=>g(f i)) (ArithmeticFusedFutureFrameEntries.clock v)) (rn (fun i=>g(f i)) (ArithmeticFusedFutureFrameEntries.cost v)) a).
 rewrite normal_comp,!rename_term_comp;reflexivity.
Qed.
Local Ltac projections:=cbn [ArithmeticFusedFutureFrameEntries.origin ArithmeticFusedFutureFrameEntries.worker ArithmeticFusedFutureFrameEntries.original_ctx ArithmeticFusedFutureFrameEntries.original_target
 ArithmeticFusedFutureFrameEntries.physical ArithmeticFusedFutureFrameEntries.duration ArithmeticFusedFutureFrameEntries.cost ArithmeticFusedFutureFrameEntries.clock ArithmeticFusedFutureFrameEntries.tick
 ArithmeticFusedFutureFrameEntries.passed ArithmeticFusedFutureFrameEntries.arity ArithmeticFusedFutureFrameEntries.domain ArithmeticFusedFutureFrameEntries.depth ArithmeticFusedFutureFrameEntries.context ArithmeticFusedFutureFrameEntries.env
 ArithmeticFusedFutureFrameEntries.source_depth ArithmeticFusedFutureFrameEntries.target_depth ArithmeticFusedFutureFrameEntries.move_setup ArithmeticFusedFutureFrameEntries.move_frame].
Lemma joint_comp s v A Y a f g:
 joint (ArithmeticFusedFutureFrameEntries.move_setup g (ArithmeticFusedFutureFrameEntries.move_setup f s))(ArithmeticFusedFutureFrameEntries.move_frame g (ArithmeticFusedFutureFrameEntries.move_frame f v)) (rn g(rn f A))(rn g(rn f Y)) a=
 joint (ArithmeticFusedFutureFrameEntries.move_setup (fun i=>g(f i)) s)(ArithmeticFusedFutureFrameEntries.move_frame (fun i=>g(f i)) v)(rn (fun i=>g(f i)) A)(rn (fun i=>g(f i)) Y) a.
Proof. unfold joint;rewrite <-!ArithmeticFusedFutureFrameEntries.source_ren,<-!ArithmeticFusedFutureFrameEntries.target_ren,!prefix_comp,worker_comp.
 projections;rewrite <-!ArithmeticFusedFutureBinderChoice.base_ren,<-!ArithmeticFusedFutureBinderChoice.log_ren,!normal_comp,!rename_term_comp;reflexivity. Qed.
Lemma shifted_comp_for s v A Y a H0 f g:
 shifted_for (ArithmeticFusedFutureFrameEntries.move_setup g (ArithmeticFusedFutureFrameEntries.move_setup f s))(ArithmeticFusedFutureFrameEntries.move_frame g (ArithmeticFusedFutureFrameEntries.move_frame f v)) (rn g(rn f A))(rn g(rn f Y)) a H0=
 shifted_for (ArithmeticFusedFutureFrameEntries.move_setup (fun i=>g(f i)) s)(ArithmeticFusedFutureFrameEntries.move_frame (fun i=>g(f i)) v)(rn (fun i=>g(f i)) A)(rn (fun i=>g(f i)) Y) a H0.
Proof. unfold shifted_for;rewrite <-!ArithmeticFusedFutureFrameEntries.class_ren,<-!ArithmeticFusedFutureFrameEntries.source_ren,<-!ArithmeticFusedFutureFrameEntries.target_ren,!normal_comp,!prefix_comp,worker_comp.
 projections;rewrite !normal_comp,!rename_term_comp;reflexivity. Qed.
Definition open_shift_for G s v A Y a X
 (fresh:derives G (conditions(ArithmeticFusedFutureBinderReturn.worker s v a))) (j:derives G (joint s v A Y a))
 (lifted:derives G ((ArithmeticSupportedLiftResult.result_for retained) (ArithmeticFusedFutureFrameEntries.classifier s)(ArithmeticFusedFutureFrameEntries.source s)(ArithmeticFusedFutureFrameEntries.target s)(ArithmeticFusedFutureBinderReturn.worker s v a)
 (ArithmeticJointWorkerData.next_data(ArithmeticFusedFutureFrameEntries.physical s)(ArithmeticFusedFutureFrameEntries.clock v)(ArithmeticFusedFutureFrameEntries.cost v))(Succ Zero)
 (ArithmeticFusedFutureFrameEntries.source_depth v)(ArithmeticFusedFutureFrameEntries.original_ctx s)(ArithmeticFusedFutureFrameEntries.target_depth v)(ArithmeticFusedFutureFrameEntries.original_target s)(ArithmeticFusedFutureFrameEntries.passed v)(ArithmeticFusedFutureFrameEntries.arity v)(ArithmeticFusedFutureFrameEntries.domain v)(ArithmeticFusedFutureFrameEntries.depth v)(ArithmeticFusedFutureFrameEntries.context v) A Y (ArithmeticFusedFutureFrameEntries.env v)))
 (cb:forall K f,mv G K f->forall H0,
 derives K (Le H0 (rn f (next_storage s v)))->
 derives K (conditions(ArithmeticFusedFutureBinderReturn.worker(ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(fun i=>rn f(a i))))->
 derives K (joint(ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(rn f A)(rn f Y)(fun i=>rn f(a i)))->
 derives K (shifted_for(ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(rn f A)(rn f Y)(fun i=>rn f(a i)) H0)->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (renaming _ _ Datatypes.S fresh) as ff;rewrite conditions_rename,worker_ren in ff.
 pose proof (renaming _ _ Datatypes.S j) as jj;rewrite joint_ren in jj.
 eapply ex_elim;[exact lifted|]. unfold shift_formula.
 eapply (cb _ Datatypes.S ltac:(intros Z d;apply under;exact(renaming _ _ Datatypes.S d)) (Var 0));[exact(and_left _ _ _ (here _ _))|apply under;exact ff|apply under;exact jj|].
 unfold shifted_for;rewrite <-ArithmeticFusedFutureFrameEntries.class_ren,<-ArithmeticFusedFutureFrameEntries.source_ren,
 <-ArithmeticFusedFutureFrameEntries.target_ren,<-worker_ren.
 cbn [ArithmeticFusedFutureFrameEntries.physical ArithmeticFusedFutureFrameEntries.clock ArithmeticFusedFutureFrameEntries.cost
 ArithmeticFusedFutureFrameEntries.move_setup ArithmeticFusedFutureFrameEntries.move_frame].
 rewrite <-ArithmeticJointWorkerDataGuards.next_data_rename.
 eapply and_right;apply here.
Defined.
Definition open_step_for G s v A Y X (h:derives G ((ArithmeticFusedFuturePhysicalBinder.step_for retained) s v A Y))
 (cb:forall K f,mv G K f->forall a H0,
 (forall i,i<4->derives K (Le (a i)(rn f(reserve s))))->
 derives K (Le H0 (rn f(next_storage s v)))->
 derives K (conditions(ArithmeticFusedFutureBinderReturn.worker(ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v) a))->
 derives K (joint(ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(rn f A)(rn f Y) a)->
 derives K (shifted_for(ArithmeticFusedFutureFrameEntries.move_setup f s)(ArithmeticFusedFutureFrameEntries.move_frame f v)(rn f A)(rn f Y) a H0)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (eliminate 4 (reserve s));[|exact h];unfold raise.
 match goal with |-derives ?K _=>pose (f:=fun i=>4+i);pose(s0:=ArithmeticFusedFutureFrameEntries.move_setup f s);pose(v0:=ArithmeticFusedFutureFrameEntries.move_frame f v);
 pose(a:=fun i=>match i with 0=>Var 3|1=>Var 2|2=>Var 1|_=>Var 0 end);
 assert (ff:derives K (conditions(ArithmeticFusedFutureBinderReturn.worker s0 v0 a))) by (exact (and_left _ _ _ (and_right _ _ _ (here _ _))));
 assert (bb:forall i,i<4->derives K (Le (a i)(rn f(reserve s)))) by
 (intros [|[|[|[|i]]]] hi;cbn [a];try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia);
 assert (jj:derives K (joint s0 v0 (rn f A)(rn f Y) a)) end.
 { unfold joint.
   unfold s0,v0;rewrite <-ArithmeticFusedFutureFrameEntries.source_ren,<-ArithmeticFusedFutureFrameEntries.target_ren.
   cbn [ArithmeticFusedFutureFrameEntries.origin ArithmeticFusedFutureFrameEntries.worker ArithmeticFusedFutureFrameEntries.original_ctx ArithmeticFusedFutureFrameEntries.original_target ArithmeticFusedFutureFrameEntries.physical ArithmeticFusedFutureFrameEntries.cost ArithmeticFusedFutureFrameEntries.clock ArithmeticFusedFutureFrameEntries.move_setup ArithmeticFusedFutureFrameEntries.move_frame].
   rewrite <-ArithmeticFusedFutureBinderChoice.base_ren,<-ArithmeticFusedFutureBinderChoice.log_ren.
   exact (and_left _ _ _ (here _ _)). }
 eapply (open_shift_for _ s0 v0 (rn f A)(rn f Y) a);[exact ff|exact jj| |].
 - unfold s0,v0;rewrite <-ArithmeticFusedFutureFrameEntries.class_ren,<-ArithmeticFusedFutureFrameEntries.source_ren,<-ArithmeticFusedFutureFrameEntries.target_ren.
   exact (and_right _ _ _ (and_right _ _ _ (here _ _))).
 -
 intros K g m H0 hb fresh joint0 shift0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (cb _ (fun i=>g(f i)) ltac:(intros Z d;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply m;apply under;exact(push 4 (reserve s) G _ d)) (fun i=>rn g(a i)) H0).
 + intros i hi;pose proof (m _ (bb i hi)) as bound0;cbn [rename_formula] in bound0;rewrite rename_term_comp in bound0;exact bound0.
 + unfold s0,v0 in hb;rewrite <-next_storage_ren,rename_term_comp in hb;exact hb.
 + unfold s0,v0 in fresh;rewrite worker_comp in fresh;exact fresh.
 + unfold s0,v0 in joint0;rewrite joint_comp in joint0;exact joint0.
 + unfold s0,v0 in shift0;rewrite shifted_comp_for in shift0;exact shift0.
Defined.
Theorem allocate_for G s v A g i Y V t U
 (H:derives G (ArithmeticFusedFutureFrameEntries.start s v)) (Store:derives G ((ArithmeticFusedFutureFrameEntries.stored_for retained) s v))
 (Clock:derives G (ArithmeticFusedFutureTypingDepth.aligned v))
 (Bound:derives G (Le (ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s))(ArithmeticFusedFutureFrameEntries.duration s)))
 (Root:derives G (fact (ArithmeticTypingOffsetParameters.src_aux (ArithmeticFusedFutureFrameEntries.target s))
 (Succ(ArithmeticTypingOffsetParameters.src_bound (ArithmeticFusedFutureFrameEntries.target s))) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf)
 [ArithmeticFusedFutureFrameEntries.target_depth v;ArithmeticFusedFutureFrameEntries.original_target s]))
 (Dom:derives G (norm s ArithmeticNormalizedProgram.Typing [ArithmeticFusedFutureFrameEntries.arity v;ArithmeticFusedFutureFrameEntries.domain v;A;unary TSort g]))
 (Nf:derives G (norm s ArithmeticNormalizedProgram.Normal [ArithmeticFusedFutureFrameEntries.arity v;A]))
 (Num:derives G (fact (ArithmeticFusedFutureFrameEntries.src_graph s)(Succ(ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s))) Natural [g;i]))
 (Computed:derives G (ArithmeticFusedFutureComputedEntry.joined (ArithmeticFusedFutureFrameEntries.local s v) A (unary TSort g) Y V))
 (Child:derives G (norm s ArithmeticNormalizedProgram.Typing [Succ(ArithmeticFusedFutureFrameEntries.arity v);binary GExtend (ArithmeticFusedFutureFrameEntries.domain v) A;t;U])):
 derives G ((ArithmeticFusedFuturePhysicalBinder.step_for retained) s v A Y).
Proof. exact ((ArithmeticFusedFuturePhysicalBinder.advance_for retained) G s v H Store A g i Y V
 (ArithmeticFusedFutureTypingDepth.next G s v A t U H Clock Child Bound) Root Dom Nf Num Computed). Qed.
Definition resumed_for s v w A Y a H0 e I:=
 let child:=ArithmeticFusedFutureBinderReturn.setup s v a in
 let next:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 e I in
 And (ArithmeticFusedFutureFrameEntries.start child next) (And ((ArithmeticFusedFutureFrameEntries.stored_for retained) child next)
 (And (ArithmeticFusedFutureBinderReturn.state child next w) (ArithmeticFusedFutureTypingDepth.aligned next))).
Theorem next_space G s v A t U e
 (old:derives G (ArithmeticFusedFutureFrameEntries.start s v))
 (typed:derives G (norm s ArithmeticNormalizedProgram.Typing [Succ(ArithmeticFusedFutureFrameEntries.arity v);binary GExtend (ArithmeticFusedFutureFrameEntries.domain v) A;t;U]))
 (budget:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s)) e)(ArithmeticFusedFutureFrameEntries.duration s))):
 derives G (Le (Add (Succ(ArithmeticFusedFutureFrameEntries.passed v)) e)(ArithmeticFusedFutureFrameEntries.duration s)).
Proof. eapply transitive;[|exact budget];apply ArithmeticAdditionOrder.monotone;[|apply reflexive].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticFusedFutureTypingDepth.source_depth G s v old)|].
 apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [Succ(ArithmeticFusedFutureFrameEntries.arity v);binary GExtend (ArithmeticFusedFutureFrameEntries.domain v) A;t;U] 0 typed).
Qed.
Theorem resume_for G s v w A Y a H0 e I t U
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (ArithmeticFusedFutureFrameEntries.maps s)(ArithmeticFusedFutureFrameEntries.worker s)
 (ArithmeticFusedFutureLiftedBudget.width w (ArithmeticFusedFutureFrameEntries.duration s))(ArithmeticFusedFutureFrameEntries.duration s)))
 (models:ArithmeticFusedFutureFrameEntries.bound s=ArithmeticFusedFutureLiftedBudget.m w (ArithmeticFusedFutureFrameEntries.duration s))
 (old:derives G (ArithmeticFusedFutureFrameEntries.start s v)) (pr:derives G (ArithmeticFusedFutureBinderReturn.state s v w))
 (floor:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (ArithmeticFusedFutureFrameEntries.classifier s)) w))
 (clock:derives G (ArithmeticFusedFutureTypingDepth.aligned v))
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a)))
 (j:derives G (joint s v A Y a)) (sh:derives G (shifted_for s v A Y a H0))
 (budget:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source (ArithmeticFusedFutureFrameEntries.origin s)) e)(ArithmeticFusedFutureFrameEntries.duration s)))
 (typed:derives G (norm s ArithmeticNormalizedProgram.Typing [Succ(ArithmeticFusedFutureFrameEntries.arity v);binary GExtend (ArithmeticFusedFutureFrameEntries.domain v) A;t;U])):
 derives G (resumed_for s v w A Y a H0 e I).
Proof.
 pose proof (next_space G s v A t U e old typed budget) as space.
 pose proof ((ArithmeticFusedFutureBinderReturn.typed_body_for retained) G s v w A Y H0 e I a fund models old pr floor fresh sh j space t U typed) as ready.
 unfold resumed_for;apply and_intro;[exact(and_left _ _ _ ready)|apply and_intro;[exact(and_right _ _ _ ready)|apply and_intro]].
 - eapply (ArithmeticFusedFutureBinderReturn.compact_for retained);[exact fund|exact old|exact pr|exact floor|exact fresh|exact sh].
 - apply ArithmeticFusedFutureTypingDepth.aligned_next;exact clock.
Qed.
End Mode.
Definition shifted s v A Y a H0:=ArithmeticSupportedLiftResult.point (ArithmeticFusedFutureFrameEntries.classifier s)(ArithmeticFusedFutureFrameEntries.source s)(ArithmeticFusedFutureFrameEntries.target s)(ArithmeticFusedFutureBinderReturn.worker s v a)
 (ArithmeticJointWorkerData.next_data(ArithmeticFusedFutureFrameEntries.physical s)(ArithmeticFusedFutureFrameEntries.clock v)(ArithmeticFusedFutureFrameEntries.cost v))(Succ Zero)
 (ArithmeticFusedFutureFrameEntries.source_depth v)(ArithmeticFusedFutureFrameEntries.original_ctx s)(ArithmeticFusedFutureFrameEntries.target_depth v)(ArithmeticFusedFutureFrameEntries.original_target s)(ArithmeticFusedFutureFrameEntries.passed v)(ArithmeticFusedFutureFrameEntries.arity v)(ArithmeticFusedFutureFrameEntries.domain v)(ArithmeticFusedFutureFrameEntries.depth v)(ArithmeticFusedFutureFrameEntries.context v) A Y (ArithmeticFusedFutureFrameEntries.env v) H0.
Definition shifted_ren := shifted_ren_for false.
Definition shifted_comp := shifted_comp_for false.
Definition open_shift := open_shift_for false.
Definition open_step := open_step_for false.
Definition allocate := allocate_for false.
Definition resumed s v w A Y a H0 e I:=
 let child:=ArithmeticFusedFutureBinderReturn.setup s v a in
 let next:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 e I in
 And (ArithmeticFusedFutureFrameEntries.start child next) (And (ArithmeticFusedFutureFrameEntries.stored child next)
 (And (ArithmeticFusedFutureBinderReturn.state child next w) (ArithmeticFusedFutureTypingDepth.aligned next))).
Definition resume := resume_for false.
End ArithmeticFusedFutureTypedBinder.
Print Assumptions ArithmeticFusedFutureTypedBinder.open_step.
Print Assumptions ArithmeticFusedFutureTypedBinder.allocate.
Print Assumptions ArithmeticFusedFutureTypedBinder.next_space.
Print Assumptions ArithmeticFusedFutureTypedBinder.resume.
Print Assumptions ArithmeticFusedFutureTypedBinder.allocate_for.
Print Assumptions ArithmeticFusedFutureTypedBinder.open_step_for.
Print Assumptions ArithmeticFusedFutureTypedBinder.resume_for.

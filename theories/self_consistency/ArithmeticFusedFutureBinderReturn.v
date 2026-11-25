(** Re-enter the compact induction with the actual four new tables and
    shifted environment returned by a binder. A source judgment for the
    proper body supplies well-formedness of its extended source context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticNormalizedProgram ArithmeticTypingContext ArithmeticSupportedLiftInstances ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticJointWorkerData ArithmeticJointFrameSyntax ArithmeticFusedZeroSelection ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureBinderChoice.
Module ArithmeticFusedFutureBinderReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Z:=ArithmeticFusedFutureLiftedBudget.ArithmeticFusedFutureLiftedBudget.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module K:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module D:=ArithmeticJointWorkerData.ArithmeticJointWorkerData.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext x a:=(binary GExtend x a).
Local Abbreviation wf N c k x:=(fact N (Succ c) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [k;x]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition worker s v a:=ArithmeticSupportedLiftInstances.output (E.physical s) (E.clock v) (E.cost v) a.
Definition setup s v a:=E.Setup (E.origin s) (worker s v a) (E.worker s) (E.maps s) (E.tables s) (E.src_graph s) (E.src_normal s) (E.src_worker s) (E.src_entries s) (E.src_maps s)
 (E.original_ctx s) (E.original_target s) (E.width s) (E.bound s) (E.price s) (E.duration s).
Definition frame s v A T H0 e I:=let cost:=D.next_data (E.physical s) (E.clock v) (E.cost v) in E.Frame (Succ (E.tick v)) cost (D.logarithm (E.clock v)) (E.source_depth v) (E.target_depth v)
 (Succ (E.passed v)) (Succ (E.arity v)) (ext (E.domain v) A) (Succ (E.depth v)) (ext (E.context v) T) (ArithmeticLiftedEnvironmentSyntax.lifted H0) e I cost.
Definition state s v w:=Z.state (K.source (E.worker s)) (E.physical s) w (E.passed v) (E.depth v) (E.arity v) (E.env v).
Section Mode.
Variable retained:bool.
Section Return.
Variables (G:list formula) (s:E.setup) (v:E.frame) (w A T H0 e I:term) (a:nat->term).
Let h:=E.duration s. Let O:=E.origin s. Let W:=E.worker s. Let maps:=E.maps s. Let S:=E.classifier s.
Let N:=E.physical s. Let Q:=E.target s. Let P:=E.source s. Let src:=E.independent s.
Let k:=E.arity v. Let n:=E.depth v. Let X:=E.domain v. Let U:=E.context v. Let V:=E.env v. Let d:=E.passed v.
Let child:=setup s v a. Let after:=frame s v A T H0 e I.
Variables (fund:derives G (Y.funded maps W (Z.width w h) h)) (models:E.bound s=Z.m w h)
 (old:derives G (E.start s v)) (pr:derives G (state s v w)) (floor:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor S) w))
 (fresh:derives G (conditions (worker s v a)))
 (lifted:derives G ((ArithmeticSupportedLiftResult.point_for retained) S P Q (worker s v a) (E.storage after) one (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s) d k X n U A T V H0))
 (joint:derives G (ArithmeticJointFrameSyntax.frame P Q (worker s v a) (B.base O W) (B.logarithm W (E.original_ctx s) (E.original_target s)) h (E.tick after) (E.clock after) (E.cost after)
 (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s) (E.passed after) (E.arity after) (E.domain after) (E.depth after) (E.context after)))
 (space:derives G (Le (Add (Succ d) e) h)).
Let prior_input:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))))))).
Let rr:=and_left _ _ _ prior_input.
Let ps:=and_left _ _ _ (and_right _ _ _ old).
Let ss:derives G (Le (syntax_bound S) w).
Proof. eapply transitive;[|exact floor];unfold ArithmeticFusedFuturePhysicalChild.source_floor;ArithmeticFusedZeroSelection.pick. Defined.
Definition compact_for:derives G (state child after w).
Proof. eapply (Z.advance G S maps W N w h d n k V X H0 (E.clock v) (E.cost v) a);
 [exact fund|exact pr|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field old]|field old|field rr|exact ss|field prior_input|field prior_input|field prior_input|exact fresh|field lifted].
Defined.
Definition ready_for (wf_body:derives G (wf (E.src_normal s) (B.source O) (Succ k) (ext X A))):
 derives G (And (E.start child after) ((E.stored_for retained) child after)).
Proof.
 pose proof (ArithmeticTypingOffsetInsertion.scope_fact G src Context [Succ k;ext X A] ps (ArithmeticTypingOffsetCarrier.wf_scope G src (Succ k) (ext X A) ps wf_body)) as ctx.
 assert (dsmall:derives G (Le (Succ d) h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact space]).
 assert (moved:derives G (ArithmeticFusedFutureLiftedReplay.input S (worker s v a) (K.source W) (E.bound s) (Succ k) (ext X A) (Succ n) (E.env after))).
 { rewrite models;eapply (Z.inputs G S maps W (worker s v a) w h (Succ d));[exact fund|exact compact_for|exact dsmall|field old|exact fresh|exact ss|exact ctx|field (and_right _ _ _ lifted)|field (and_right _ _ _ lifted)]. }
 unfold E.start;apply and_intro;[|field (and_right _ _ _ lifted)].
 repeat first [exact joint|exact wf_body|exact space|exact moved|field old|apply and_intro].
Defined.
Definition typed_body_for t B0 (H:derives G (fact (E.src_normal s) (Succ (B.source O)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ k;ext X A;t;B0])):
 derives G (And (E.start child after) ((E.stored_for retained) child after)).
Proof. eapply ready_for;eapply ArithmeticTypingContext.typing_context;[exact (ArithmeticTypingOffsetSetup.source_auxiliary _ src ps)|exact H]. Defined.
End Return.
End Mode.
Definition compact := compact_for false.
Definition ready := ready_for false.
Definition typed_body := typed_body_for false.
End ArithmeticFusedFutureBinderReturn.
Print Assumptions ArithmeticFusedFutureBinderReturn.compact.
Print Assumptions ArithmeticFusedFutureBinderReturn.typed_body.

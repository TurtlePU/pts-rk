(** Attach residual validity to the two witnesses returned by the physical
    binder worker. The original replay identifies their shape. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionLeaves
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedBinders ArithmeticFusedFutureFrameEntries ArithmeticFusedBinderAssembly
 ArithmeticFusedBinderOutputs ArithmeticFusedSpineImages ArithmeticFusedCapturedMemory ArithmeticFusedGradedLeaves ArithmeticSupportedLiftResult
 ArithmeticLiftedEnvironmentSyntax ArithmeticFusedResidualObservation ArithmeticFusedIndexedSlots ArithmeticFusedIndexedProductOutput
 ArithmeticFusedIndexedMemoryResult ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedOutputs
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureComputedEntry ArithmeticFusedEnvironmentWidth.
Module ArithmeticFusedOuterBinderOutput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation one:=(Succ Zero). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort). Local Abbreviation rn:=rename_term.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation valid:=ArithmeticFusedIndexedSlots.result.
Local Abbreviation before:=ArithmeticFusedFutureGuardedResult.result.
Local Abbreviation after:=ArithmeticFusedIndexedMemoryResult.result.
Local Abbreviation width0 s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Definition subject (abstraction:bool) A b t:=if abstraction then lam A t else pi A b.
Definition classifier0 (abstraction:bool) A b r:=if abstraction then pi A b else sort r.
Lemma subject_ren k A b t f:rn f (subject k A b t)=subject k (rn f A) (rn f b) (rn f t).
Proof. destruct k;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma classifier_ren k A b r f:rn f (classifier0 k A b r)=classifier0 k (rn f A) (rn f b) (rn f r).
Proof. destruct k;[apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticArgumentPruning.unary_rename]. Qed.
Definition parts (k:bool) J n E A b t Y B u H0:=And (replaced J one n E A Y)
 (And (ArithmeticSupportedLiftResult.shifted J E H0) (And (replaced J one (Succ n) (lift H0) b B)
 (if k then replaced J one (Succ n) (lift H0) t u else Eq Zero Zero))).
Lemma parts_ren k J n E A b t Y B u H0 f:rename_formula f (parts k J n E A b t Y B u H0)=
 parts k (rename_parameters f J) (rn f n) (rn f E) (rn f A) (rn f b) (rn f t) (rn f Y) (rn f B) (rn f u) (rn f H0).
Proof. destruct k;unfold parts;cbn [rename_formula];rewrite !replaced_rename,ArithmeticSupportedLiftResult.shifted_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Definition names G k J n E A b t Y B u H0 r x V
 (m:derives G (conditions J)) (p:derives G (parts k J n E A b t Y B u H0))
 (subject_row:derives G (replaced J one n E (subject k A b t) x))
 (classifier_row:derives G (replaced J one n E (classifier0 k A b r) V)):
 derives G (And (Eq (subject k Y B u) x) (Eq (classifier0 k Y B r) V)).
Proof.
 pose (bind:=ArithmeticFusedBinderOutputs.binder G J).
 pose proof (and_left _ _ _ p) as dom. pose proof (and_right _ _ _ p) as rows.
 pose proof (and_left _ _ _ rows) as sh. pose proof (and_right _ _ _ rows) as child.
 destruct k;apply and_intro.
 - exact (bind true one n E A t Y u H0 x m dom sh (and_right _ _ _ child) subject_row).
 - exact (bind false one n E A b Y B H0 V m dom sh (and_left _ _ _ child) classifier_row).
 - exact (bind false one n E A b Y B H0 x m dom sh (and_left _ _ _ child) subject_row).
 - exact (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker J) one n E r V
   (ArithmeticFusedBinderAssembly.functional G J m) classifier_row).
Defined.
Definition finish G O s v seed g k A b t Y B u H0 r
 (started:derives G (start s v)) (p:derives G (parts k (interpretation s) (depth v) (env v) A b t Y B u H0))
 (actual:derives G (before (local s v) (worlds s v) (width0 s) (subject k A b t) (classifier0 k A b r)))
 (semantic:derives G (valid (worlds s v) seed g (depth v) (context v) (subject k Y B u) (classifier0 k Y B r))):
 derives G (after O (source s) (tick v) (local s v) (worlds s v) (width0 s) seed g (subject k A b t) (classifier0 k A b r)).
Proof.
 eapply ArithmeticFusedFutureGuardedOutputs.open_result;[exact actual|]. intros J f mv x V bx bv h.
 rewrite ArithmeticFusedIndexedMemoryResult.result_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,source_ren,subject_ren,classifier_ren.
 rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,subject_ren,classifier_ren in h.
 pose proof (mv _ p) as cp;rewrite parts_ren,ArithmeticFusedFutureFrameEntries.interp_ren in cp.
 pose proof (mv _ started) as st;rewrite start_ren in st. pose (s':=move_setup f s);pose (v':=move_frame f v).
 pose proof (and_left _ _ _ h) as jo. pose proof (and_left _ _ _ jo) as out.
 pose proof (names J k (interpretation s') (depth v') (env v') (rn f A) (rn f b) (rn f t) (rn f Y) (rn f B) (rn f u) (rn f H0) (rn f r) x V
 (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ st) cp (and_left _ _ _ out) (and_left _ _ _ (and_right _ _ _ out))) as eq.
 pose proof (mv _ semantic) as va;rewrite ArithmeticFusedIndexedSlots.result_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,subject_ren,classifier_ren in va.
 eapply ArithmeticFusedIndexedMemoryResult.introduce;[exact bx|exact bv|].
 apply and_intro;[apply and_intro|].
 - apply and_intro;[exact jo|apply and_intro].
   + exact (ArithmeticFusedGradedLeaves.node_bound _ _ _ _ _ _ _ st jo).
   + eapply ArithmeticFusedIndexedProductOutput.transport;[exact (and_left _ _ _ eq)|exact (and_right _ _ _ eq)|exact va].
 - destruct k.
   + apply ArithmeticFusedCapturedMemory.selective_literal,ArithmeticTypedEnvironment.lambda_intro.
   + apply ArithmeticFusedCapturedMemory.selective_rigid. eapply ArithmeticFusedSpineImages.transfer;
     [exact (and_left _ _ _ eq)|apply ArithmeticTypedBinders.product_not_lambda].
 - destruct k;apply imp_intro,imp_intro,false_elim.
   + eapply imp_elim;[apply under,here|apply ArithmeticTypedEnvironment.lambda_intro].
   + eapply imp_elim;[do 2 apply under;eapply ArithmeticFusedSpineImages.transfer;
     [exact (and_left _ _ _ eq)|apply ArithmeticTypedBinders.product_not_lambda]|apply here].
Defined.
End ArithmeticFusedOuterBinderOutput.
Print Assumptions ArithmeticFusedOuterBinderOutput.finish.

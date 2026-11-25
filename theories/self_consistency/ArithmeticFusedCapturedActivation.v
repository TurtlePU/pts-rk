(** A returned ungraded origin becomes usable at a classified product.
    All ORIGINAL grades are recovered from actual zero computation; no
    source top-typehood or future call result is part of the memory. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureCompactChoice ArithmeticFusedZeroSelection
 ArithmeticFusedZeroSelectionActions ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedCall
 ArithmeticFusedCapturedIndexCall ArithmeticFusedCapturedMemory ArithmeticFusedCapturedOrigin ArithmeticFusedClosureEnvironment
 ArithmeticFusedZeroFrameWitnesses ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelResetGrade.
Module ArithmeticFusedCapturedActivation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Record requirements G O s v:Type:=Requirements {
 width_bound:derives G (Le (width s) (bound s));
 funded:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s));
 started:derives G (start s v);
 source_bound:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s));
 time_bound:derives G (Le (Succ (Add (Succ (tick v)) (normal_bound O))) (duration s));
 span_bound:derives G (Le (normal_bound O) (remaining v));
 original:derives G (conditions O);
 prefix:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedCapturedPrefix.target s v));
 wellformed:derives G (ArithmeticFusedCapturedCall.target_wf s v)}.
Arguments width_bound {G O s v} _.
Arguments funded {G O s v} _.
Arguments started {G O s v} _.
Arguments source_bound {G O s v} _.
Arguments time_bound {G O s v} _.
Arguments span_bound {G O s v} _.
Arguments original {G O s v} _.
Arguments prefix {G O s v} _.
Arguments wellformed {G O s v} _.
Definition transfer G J f (mv:ArithmeticFusedZeroFrameWitnesses.move G J f) O s v (H:requirements G O s v):
 requirements J (rename_parameters f O) (move_setup f s) (move_frame f v).
Proof. constructor.
 - exact (mv _ (width_bound H)).
 - pose proof (mv _ (funded H)) as HF;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in HF;exact HF.
 - pose proof (mv _ (started H)) as HS;rewrite start_ren in HS;exact HS.
 - pose proof (mv _ (source_bound H)) as HS;cbn [rename_formula] in HS;rewrite ArithmeticFusedZeroSelectionActions.old_ren in HS;exact HS.
 - exact (mv _ (time_bound H)).
 - exact (mv _ (span_bound H)).
 - pose proof (mv _ (original H)) as HM;rewrite conditions_rename in HM;exact HM.
 - pose proof (mv _ (prefix H)) as HP;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedCapturedPrefix.target_ren in HP;exact HP.
 - pose proof (mv _ (wellformed H)) as HW;rewrite ArithmeticFusedCapturedCall.target_wf_ren in HW;exact HW.
Defined.
Definition from_call G O P s v q k C E t B
 (IN:derives G (ArithmeticFusedCapturedIndexCall.inputs false Zero O P s v q k C E t B)):
 requirements G O s v.
Proof. constructor;field (and_right _ _ _ IN). Defined.
Definition call_inputs G O P s v u V q k C E t B (H:requirements G O s v)
 (MEM:derives G (ArithmeticFusedCapturedMemory.origin_point O (K s) P (ArithmeticFusedCapturedPrefix.target s v)
 (bound s) (tick v) (depth v) (context v) u V q k C E t B)):
 derives G (ArithmeticFusedCapturedIndexCall.inputs false Zero O P s v q k C E t B).
Proof.
 assert (ENV:derives G (ArithmeticFusedClosureEnvironment.enveloped O P (ArithmeticFusedCapturedPrefix.target s v)
 (K s) (bound s) q k C (depth v) (context v) E)) by (field MEM).
 unfold ArithmeticFusedCapturedIndexCall.inputs,ArithmeticFusedCapturedIndexCall.core;
 do 12 (apply and_intro;[first [exact (width_bound H)|exact (funded H)|exact (started H)|exact (source_bound H)|
 exact (time_bound H)|exact (span_bound H)|exact (original H)|exact (prefix H)|field MEM|field ENV]|]);exact (wellformed H).
Defined.
Definition proper G O P s v u V q k C E t B r X Z (H:requirements G O s v)
 (MEM:derives G (ArithmeticFusedCapturedMemory.origin_point O (K s) P (ArithmeticFusedCapturedPrefix.target s v)
 (bound s) (tick v) (depth v) (context v) u V q k C E t B))
 (EQ:derives G (Eq V (pi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v) (pi X Z))):
 derives G (ArithmeticFusedCapturedOrigin.proper O k C t B r).
Proof.
 pose proof (call_inputs G O P s v u V q k C E t B H MEM) as IN.
 assert (PR:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (depth v) E B (pi X Z))).
 { assert (PV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (depth v) E B V)) by (field MEM).
   eapply ArithmeticFactTransport.transport;[|exact PV];do 4 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt]. }
 assert (LA:derives G (ArithmeticTypedEnvironmentSyntax.lambda t)) by (field MEM).
 pose proof (push 2 t G _ IN) as PI;unfold raise in PI;rewrite ArithmeticFusedCapturedIndexCall.inputs_ren in PI.
 pose proof (push 2 t G _ PR) as PP;unfold raise in PP;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in PP.
 pose proof (push 2 t G _ CL) as PC;unfold raise in PC;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename,ArithmeticBinaryConstructors.binary_rename,interp_ren in PC.
 unfold ArithmeticFusedCapturedOrigin.proper;eapply ArithmeticBoundedBlockMapping.map_block;[|exact LA].
 apply and_intro;[apply here|].
 eapply (ArithmeticFusedCapturedIndexCall.rank_total _ (up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
 (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v) (up 2 q) (up 2 k) (up 2 C) (up 2 E)
 (up 2 t) (up 2 B) (Var 1) (Var 0) (up 2 r) (up 2 X) (up 2 Z));
 [apply under;exact PI|apply here|apply under;exact PP|apply under;exact PC].
Defined.
Definition activated_point O K P Q m tick n D u V r q k C E t B:=And
 (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D u V q k C E t B)
 (ArithmeticFusedCapturedOrigin.proper O k C t B r).
Definition activated O K P Q m tick n D u V r:=exists_block 6 (ArithmeticFusedCapturedMemory.origin_box O m)
 (activated_point (up_parameters 6 O) (up_parameters 6 K)
 (ArithmeticTypingOffsetParameters.up_parameters 6 P) (ArithmeticTypingOffsetParameters.up_parameters 6 Q)
 (up 6 m) (up 6 tick) (up 6 n) (up 6 D) (up 6 u) (up 6 V) (up 6 r)
 (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma activated_point_ren O K P Q m tick n D u V r q k C E t B f:rename_formula f (activated_point O K P Q m tick n D u V r q k C E t B)=activated_point (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f r) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f B).
Proof. unfold activated_point;cbn [rename_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_ren,ArithmeticFusedCapturedOrigin.proper_ren;reflexivity. Qed.
Lemma activated_ren O K P Q m tick n D u V r f:rename_formula f (activated O K P Q m tick n D u V r)=activated (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f r).
Proof. unfold activated;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticFusedCapturedMemory.origin_box_ren,activated_point_ren,!up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma activated_point_sub O K P Q m tick n D u V r q k C E t B f:subst_formula f (activated_point O K P Q m tick n D u V r q k C E t B)=activated_point (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f r) (subst_term f q) (subst_term f k) (subst_term f C) (subst_term f E) (subst_term f t) (subst_term f B).
Proof. unfold activated_point;cbn [subst_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_sub,ArithmeticFusedCapturedOrigin.proper_sub;reflexivity. Qed.
Lemma activated_sub O K P Q m tick n D u V r f:subst_formula f (activated O K P Q m tick n D u V r)=activated (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f r).
Proof. unfold activated;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticFusedCapturedMemory.origin_box_sub,activated_point_sub,!up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma activated_bounded O K P Q m tick n D u V r:bounded (activated O K P Q m tick n D u V r).
Proof. apply exists_bounded,bounded_and;[apply ArithmeticFusedCapturedMemory.origin_point_bounded|apply ArithmeticFusedCapturedOrigin.proper_bounded]. Qed.
Definition activate G O P s v u V r X Z (H:requirements G O s v)
 (MEM:derives G (ArithmeticFusedCapturedMemory.origin O (K s) P (ArithmeticFusedCapturedPrefix.target s v)
 (bound s) (tick v) (depth v) (context v) u V))
 (EQ:derives G (Eq V (pi X Z)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) r (depth v) (context v) (pi X Z))):
 derives G (activated O (K s) P (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V r).
Proof.
 pose (L:=ArithmeticFusedCapturedMemory.origin_box O (bound s)).
 pose proof (push 6 L G _ EQ) as PE;unfold raise in PE;cbn [rename_formula] in PE;rewrite ArithmeticBinaryConstructors.binary_rename in PE.
 pose proof (push 6 L G _ CL) as PC;unfold raise in PC;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename,ArithmeticBinaryConstructors.binary_rename,interp_ren in PC.
 unfold activated;eapply ArithmeticBoundedBlockMapping.map_block;[|exact MEM].
 match goal with |-derives (?A::?Ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 6 L G A);
 pose (HH:=transfer G (A::Ctx) (fun i=>6+i) mv O s v H) end.
 apply and_intro;[apply here|].
 eapply (proper _ (up_parameters 6 O) (ArithmeticTypingOffsetParameters.up_parameters 6 P)
 (move_setup (fun j=>6+j) s) (move_frame (fun j=>6+j) v) (up 6 u) (up 6 V)
 (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (up 6 r) (up 6 X) (up 6 Z) HH);
 [rewrite <-ArithmeticFusedCapturedPrefix.target_ren;apply here|apply under;exact PE|apply under;exact PC].
Defined.
End ArithmeticFusedCapturedActivation.
Print Assumptions ArithmeticFusedCapturedActivation.call_inputs.
Print Assumptions ArithmeticFusedCapturedActivation.proper.
Print Assumptions ArithmeticFusedCapturedActivation.activate.

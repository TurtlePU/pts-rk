(** Descend another physical binder with a proper child's computed
    annotation. The physical worker can already exceed the compact worker.
    Their proved inclusion exports the child's actual Replace to the
    current physical table; no new worker-construction model is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticJointFrameSyntax ArithmeticJointBinderFrame ArithmeticJointWorkerStorage ArithmeticFusedZeroSelection ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedBinderAssembly.
Module ArithmeticFusedFuturePhysicalBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module F:=ArithmeticFusedFutureComputedEntry.ArithmeticFusedFutureComputedEntry.
Module J:=ArithmeticJointFrameSyntax.ArithmeticJointFrameSyntax.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module K:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module N:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation norm T V op xs:=(fact T (Succ V) (N.slot op) xs).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Section Mode.
Variable retained:bool.
Definition step_for s v A Y:=let b:=B.base (E.origin s) (E.worker s) in let log:=B.logarithm (E.worker s) (E.original_ctx s) (E.original_target s) in
 (J.package_for retained) (ArithmeticJointWorkerStorage.reserved b log (E.duration s)) b log (E.duration s) (E.tick v) (E.classifier s) (E.source s) (E.target s) (E.physical s)
 (E.clock v) (E.cost v) one (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s) (E.passed v) (E.arity v) (E.domain v) (E.depth v) (E.context v) A Y (E.env v).
Section Binder.
Variables (G:list formula) (s:E.setup) (v:E.frame).
Let O:=E.origin s. Let W:=E.worker s. Let K0:=K.source W. Let S:=E.classifier s. Let f:=E.local s v.
Let SP:=E.source s. Let Q:=E.target s. Let src:=E.independent s. Let phys:=E.physical s. Let hi:=E.interpretation s.
Let C:=B.source O. Let k:=E.arity v. Let D:=E.domain v. Let n:=E.depth v. Let X:=E.context v. Let Z:=E.env v.
Variables (input:derives G (E.start s v)) (stored:derives G ((E.stored_for retained) s v)).
Let ready:=and_left _ _ _ input.
Let mp:=and_left _ _ _ ready. Let spec:=and_right _ _ _ ready. Let mq:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ spec)).
Let mj:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ spec))).
Let ms:=and_left _ _ _ (and_right _ _ _ input).
Let frame:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input))).
Let prefix:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame))).
Let replay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input)))))))).
Let rr:=and_left _ _ _ replay.
Definition source_fact op xs (H:derives G (norm (E.src_normal s) C op xs)):
 derives G (norm (P.src_aux SP) C op xs).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact G C C C C (E.src_graph s) (P.src_original SP) (E.src_normal s) (P.src_aux SP) op xs);
 [apply reflexive|apply reflexive|exact (ArithmeticTypingOffsetSetup.source_original _ src ms)|exact (ArithmeticTypingOffsetSetup.source_original _ SP mp)|
 exact (ArithmeticTypingOffsetSetup.source_auxiliary _ src ms)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ SP mp)|exact H].
Defined.
Definition advance_for A g gv Y V (next:derives G (Le (Succ (E.tick v)) (E.duration s)))
 (target_root:derives G (norm (P.src_aux Q) (P.src_bound Q) N.Wf [E.target_depth v;E.original_target s]))
 (ty:derives G (norm (E.src_normal s) C N.Typing [k;D;A;unary TSort g]))
 (nf:derives G (norm (E.src_normal s) C N.Normal [k;A]))
 (num:derives G (fact (E.src_graph s) (Succ C) Natural [g;gv]))
 (joined:derives G (F.joined f A (unary TSort g) Y V)):derives G (step_for s v A Y).
Proof.
 assert (nt:derives G (typing hi n X Y (unary TSort g))) by (eapply (ArithmeticFusedBinderAssembly.at_sort _ S hi one k D n X Z A g Y V);[exact mj|field joined]).
 assert (arg:derives G (replaced phys one n Z A Y)).
 { eapply (ArithmeticTypedDestinationCarriers.worker _ K0 phys ArithmeticHereditaryProgram.Replace);[field rr|field rr|field rr|field rr|field (and_left _ _ _ (and_right _ _ _ joined))]. }
 assert (physical:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S SP Q phys (E.storage v) one (E.source_depth v) (E.original_ctx s)
 (E.target_depth v) (E.original_target s) (E.passed v) k D n X Z)) by (apply and_intro;[field replay|apply and_intro;[field replay|exact stored]]).
 unfold step_for;eapply ((ArithmeticJointBinderFrame.construct_for retained) G phys (B.base O W) (B.logarithm W (E.original_ctx s) (E.original_target s)) (E.tick v) (E.duration s) (E.clock v) (E.cost v)
 C (B.srct (E.tables s)) (B.srcn (E.tables s)) (P.src_bound Q) (B.dstt (E.tables s)) (B.dstn (E.tables s)) (B.srcm (E.tables s)) (B.dstm (E.tables s))
 S (E.storage v) one (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s) (E.passed v) k D n X A Y Z g gv);
 [apply B.floor|exact next|field frame|field rr|exact mp|exact mq|field frame|field frame|field frame|unfold B.base;ArithmeticFusedZeroSelection.pick|
 exact (source_fact _ _ ltac:(field input))|exact target_root|exact prefix|exact (source_fact _ _ ty)|exact (source_fact _ _ nf)| |exact nt|exact arg|exact (original_model _ S ltac:(field input))|exact physical].
 eapply (ArithmeticModelCarrier.original_fact _ C C (E.src_graph s) (P.src_original SP));[apply reflexive|exact (ArithmeticTypingOffsetSetup.source_original _ src ms)|
 exact (ArithmeticTypingOffsetSetup.source_original _ SP mp)|exact num].
Defined.
End Binder.
End Mode.
Definition step s v A Y:=let b:=B.base (E.origin s) (E.worker s) in let log:=B.logarithm (E.worker s) (E.original_ctx s) (E.original_target s) in
 J.package (ArithmeticJointWorkerStorage.reserved b log (E.duration s)) b log (E.duration s) (E.tick v) (E.classifier s) (E.source s) (E.target s) (E.physical s)
 (E.clock v) (E.cost v) one (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s) (E.passed v) (E.arity v) (E.domain v) (E.depth v) (E.context v) A Y (E.env v).
Definition advance := advance_for false.
End ArithmeticFusedFuturePhysicalBinder.
Print Assumptions ArithmeticFusedFuturePhysicalBinder.advance.

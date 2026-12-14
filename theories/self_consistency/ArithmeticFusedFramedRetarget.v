(** A remembered origin can use any smaller physical prefix and its own
    insertion table. All captured source witnesses remain the same. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount ArithmeticSupportedEnvironmentReamount
 ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedMemory ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedCapturedSlots
 ArithmeticFusedIndexedWindow ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureTyping
 ArithmeticFusedMemoryResult ArithmeticFusedIndexedMemoryResult ArithmeticFusedCapturedPrefix ArithmeticFusedGradedLeaves ArithmeticFusedGradedResult.
Module ArithmeticFusedFramedRetarget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation at0:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation offset:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation world:=ArithmeticFusedFutureGuardedWorld.Parameters.
Local Abbreviation wr:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation env0:=ArithmeticFusedClosureEnvironment.enveloped.
Local Abbreviation cap:=ArithmeticFusedCapturedMemory.origin_box.
Local Abbreviation orig:=ArithmeticFusedCapturedSlotOriginReturn.origin.
Local Abbreviation slot:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation narrow:=ArithmeticFusedFutureWindow.narrow.
Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation point:=ArithmeticFusedIndexedMemoryResult.point.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition environment G O P Q K m q k C n D E e I (within:derives G (Le e (ArithmeticTypingOffsetParameters.amount Q)))
 (old:derives G (env0 O P Q K m q k C n D E)):derives G (env0 O P (at0 Q e I) K m q k C n D E).
Proof.
 pose proof (and_left _ _ _ old) as st. pose proof (and_right _ _ _ st) as rows.
 apply and_intro;[|field old]. apply and_intro;[field st|apply and_intro;[|field rows]].
 eapply ArithmeticSupportedEnvironmentReamount.environment;[exact within|field rows].
Defined.
Definition memory G O K P Q m tick n D u V q k C E t B e I (within:derives G (Le e (ArithmeticTypingOffsetParameters.amount Q)))
 (old:derives G (ArithmeticFusedCapturedMemory.origin_point O K P Q m tick n D u V q k C E t B)):
 derives G (ArithmeticFusedCapturedMemory.origin_point O K P (at0 Q e I) m tick n D u V q k C E t B).
Proof. apply and_intro;[field old|apply and_intro;[field old|apply and_intro;[eapply environment;[exact within|field old]|field old]]]. Defined.
Definition slots G K J q root h pr seed high e g n D E (within:derives G (Le e h)) (grade:derives G (Le g high))
 (old:derives G (slot K J (world q root h pr) seed high n D E)):
 derives G (slot K J (world q root e pr) seed g n D E).
Proof.
 pose (b:=ArithmeticFusedCapturedSlots.box K J).
 pose proof (push 3 b G _ old) as ov;unfold raise in ov;rewrite ArithmeticFusedCapturedSlots.slots_ren in ov.
 pose proof (push 3 b G _ within) as ew. pose proof (push 3 b G _ grade) as gl.
 apply introduce,imp_intro,imp_intro;eapply (ArithmeticFusedIndexedWindow.shrink _ (offset 3 q) (up 3 root) (up 3 pr) (up 3 e) (up 3 h) (up 3 seed) (up 3 g) (up 3 high));
 [do 2 apply under;exact ew|do 2 apply under;exact gl|].
 eapply (ArithmeticFusedCapturedSlots.use _ (up_parameters 3 K) (up_parameters 3 J) _ _ _ (up 3 n) (up 3 D) (up 3 E) (Var 2));
 [do 2 apply under;exact ov|apply under,here|apply here].
Defined.
Definition origin G O K J P Q W root h pr m tick0 seed high e g I n D u V
 (amount:derives G (Le e (ArithmeticTypingOffsetParameters.amount Q))) (within:derives G (Le e h)) (grade:derives G (Le g high))
 (old:derives G (orig O K J P Q (world W root h pr) m tick0 seed high n D u V)):
 derives G (orig O K J P (at0 Q e I) (world W root e pr) m tick0 seed g n D u V).
Proof.
 pose proof (push 6 (cap O m) G _ amount) as am. pose proof (push 6 (cap O m) G _ within) as wh.
 pose proof (push 6 (cap O m) G _ grade) as gr.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact old].
 apply and_intro.
 - rewrite ArithmeticSupportedEnvironmentReamount.at_up;eapply memory;[apply under;exact am|eapply and_left;apply here].
 - eapply slots;[apply under;exact wh|apply under;exact gr|eapply and_right;apply here].
Defined.
Definition joined G s v e I t A u V (within:derives G (Le e (remaining v))) (old:derives G (joint (local s v) t A u V)):
 derives G (joint (local s (narrow v e I)) t A u V).
Proof.
 apply and_intro;[field old|apply and_intro;[field old|apply and_intro;[field old|]]].
 eapply (ArithmeticSupportedEnvironmentReamount.futures G (ArithmeticFusedCapturedPrefix.target s v) (interpretation s) (depth v) (context v) u V e I);
 [exact within|field (and_left _ _ _ (and_right _ _ _ old))|field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))|field old].
Defined.
Definition result G O s v e I seed high g t A u V (next:=narrow v e I)
 (st:derives G (start s next)) (within:derives G (Le e (remaining v))) (gr:derives G (Le g high))
 (old:derives G (point O (source s) (tick v) (local s v) (wr s v) seed high t A u V)):
 derives G (point O (source s) (tick next) (local s next) (wr s next) seed g t A u V).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ old)) as formed.
 pose proof (joined G s v e I t A u V within (and_left _ _ _ formed)) as nextrow.
 assert (keep:derives G (ArithmeticFusedIndexedMemoryResult.selective O (source s) (tick next) (local s next) (wr s next) seed g t u V)).
 { apply imp_intro,imp_intro;eapply (origin _ O _ _ (source s) (ArithmeticFusedCapturedPrefix.target s v) (target s) (target_depth v) (remaining v) _ (bound s) (tick v) seed high e g I);
   [do 2 apply under;exact within|do 2 apply under;exact within|do 2 apply under;exact gr|].
   eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact (and_right _ _ _ old)|apply under,here]|apply here]. }
 apply and_intro;[apply and_intro|exact keep].
 - apply and_intro;[exact nextrow|apply and_intro;[exact (ArithmeticFusedGradedLeaves.node_bound G s next t A u V st nextrow)|]].
   eapply ArithmeticFusedIndexedWindow.shrink;[exact within|exact gr|field formed].
 - apply imp_intro,imp_intro;eapply ArithmeticFusedCapturedSlotOriginReturn.forget.
   eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact keep|apply under,here]|apply here].
Defined.
End ArithmeticFusedFramedRetarget.
Print Assumptions ArithmeticFusedFramedRetarget.origin.
Print Assumptions ArithmeticFusedFramedRetarget.result.

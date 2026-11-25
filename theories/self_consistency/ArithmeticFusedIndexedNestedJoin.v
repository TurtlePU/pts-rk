(** Match a captured body return to the literal strict output. Agreement of
    the subject suffices. The destination typing table identifies its type. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticQuantifierBlocks ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypingOffsetOrigin ArithmeticTypingFunctionality
 ArithmeticCheckerFacts ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureTyping
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedCapturedSlotOriginReturn ArithmeticFusedTerminalProductGrades ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedSlots
 ArithmeticFusedResidualObservation ArithmeticFusedGradedResult ArithmeticFusedResidualResult ArithmeticFusedGradedLeaves ArithmeticFusedIndexedMemoryResult
 ArithmeticFusedCapturedSlotOriginCall ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedMemory.
Module ArithmeticFusedIndexedNestedJoin.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation dst:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation orig:=ArithmeticFusedCapturedSlotOriginReturn.origin.
Local Abbreviation valid:=ArithmeticFusedResidualObservation.validity.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Lemma joint_sub L t A u V f:subst_formula f (joint L t A u V)=
 joint (F.sub f L) (subst_term f t) (subst_term f A) (subst_term f u) (subst_term f V).
Proof. unfold joint,ArithmeticFusedFutureComputedEntry.joined,ArithmeticFusedFutureComputedEntry.anchored,
 ArithmeticTypingOffsetOrigin.type_scope;cbn [subst_formula].
 rewrite ArithmeticTypedReplacementSyntax.point_subst,!replaced_subst,!ArithmeticCheckerFacts.fact_subst,
  ArithmeticFusedFutureTyping.all_sub;reflexivity. Qed.
Local Lemma local_inst L t:F.sub (replace_zero t) (F.ren Datatypes.S L)=L.
Proof. unfold F.sub,F.ren;rewrite F.action_compose;rewrite <-(F.identity L) at 2;
 apply F.action_ext;intro x;apply ArithmeticEquality.instantiate_shift_term. Qed.
Local Ltac apply_move mv eq h:=unfold inst in mv;rewrite !joint_sub,!local_inst,!ArithmeticEquality.instantiate_shift_term in mv;exact (mv eq h).
Definition subject G L t A x V y (h:derives G (joint L t A x V)) (eq:derives G (Eq x y)):
 derives G (joint L t A y V).
Proof. pose proof (eq_subst G x y (joint (F.ren Datatypes.S L) (shift_term t) (shift_term A) (Var 0) (shift_term V))) as mv;
 apply_move mv eq h. Defined.
Definition classifier G L t A y V U (h:derives G (joint L t A y V)) (eq:derives G (Eq V U)):
 derives G (joint L t A y U).
Proof. pose proof (eq_subst G V U (joint (F.ren Datatypes.S L) (shift_term t) (shift_term A) (shift_term y) (Var 0))) as mv;
 apply_move mv eq h. Defined.
Definition lower G O K0 J P Q W m tick0 seed g high n D y V (grade:derives G (Le g high))
 (large:derives G (orig O K0 J P Q W m tick0 seed high n D y V)):
 derives G (orig O K0 J P Q W m tick0 seed g n D y V).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 6 (ArithmeticFusedCapturedMemory.origin_box O m) G _ grade) as le.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact large].
 apply and_intro;[eapply and_left;apply here|eapply ArithmeticFusedTerminalProductGrades.slots;[apply under;exact le|eapply and_right;apply here]].
Defined.
Definition matched G O s v seed g high t A x U y V r
 (started:derives G (start s v)) (grade:derives G (Le g high))
 (known:derives G (joint (local s v) t A x U)) (same:derives G (Eq x y))
 (returned:derives G (ArithmeticFusedCapturedSlotOriginCall.returned O (K s) (interpretation s) (source s) (dst s v)
   (world s v) (bound s) (tick v) seed high (depth v) (context v) y V r))
 (body:derives G (valid (world s v) seed g (ArithmeticFusedGradedResult.root (local s v) y V))):
 derives G (ArithmeticFusedIndexedMemoryResult.point O (source s) (tick v) (local s v) (world s v) seed g t A y V).
Proof.
 pose (at_y:=subject G (local s v) t A x U y known same).
 pose (md:=ArithmeticFusedFutureGuardedCompletion.target_model G s v started).
 assert (one:derives G (Eq U V)).
 { eapply ArithmeticTypingFunctionality.type_unique;[exact (original_model _ _ md)|exact (normal_model _ _ md)|
   field (and_left _ _ _ at_y)|exact (and_left _ _ _ returned)]. }
 pose (at_V:=classifier G (local s v) t A y U V at_y one).
 assert (memory:derives G (Imp (lambda y) (orig O (K s) (interpretation s) (source s) (dst s v) (world s v) (bound s) (tick v) seed g (depth v) (context v) y V))).
 { apply imp_intro;eapply lower;[apply under;exact grade|eapply imp_elim;[apply under;field returned|apply here]]. }
 apply and_intro;[apply and_intro|apply imp_intro,under;exact memory].
 - apply and_intro;[exact at_V|apply and_intro;[exact (ArithmeticFusedGradedLeaves.node_bound G s v t A y V started at_V)|exact body]].
 - apply imp_intro,imp_intro;eapply ArithmeticFusedCapturedSlotOriginReturn.forget.
   eapply imp_elim;[do 2 apply under;exact memory|apply here].
Defined.
End ArithmeticFusedIndexedNestedJoin.
Print Assumptions ArithmeticFusedIndexedNestedJoin.matched.

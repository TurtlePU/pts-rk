(** Read the locally supported environment in its actual physical context.
    The current normalized Wf can reside only in the output checker. At
    zero further insertions the actual prefix supplies context, code and
    well-formedness, and the original zero lookup map supplies identity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinderPrefixes
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticWorkerConstructionSetup ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticOffsetPrefixLookup ArithmeticTypingOffsetReamount
 ArithmeticFixedOriginInterpretation ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureSibling ArithmeticFusedFutureTyping ArithmeticFusedFutureFrameAnchor ArithmeticFusedTerminalEnvironment ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedFutureCurrent.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module T:=ArithmeticFusedFutureTyping.ArithmeticFusedFutureTyping.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module R:=ArithmeticTypingOffsetReamount.ArithmeticTypingOffsetReamount.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ck F0:=(ArithmeticWorkerConstructionSetup.source (F.construction F0)).
Local Abbreviation world:=ArithmeticFusedFutureSibling.world.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition zero_world G Q e I k C d n X (m:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (st:derives G (ArithmeticTypedOffsetPrefix.state Q k C d X))
 (eq:derives G (Eq n (Add k d))) (size:derives G (Le X (ArithmeticFixedOriginInterpretation.seed Q))):
 derives G (world (R.at_amount Q e I) n X Zero X).
Proof.
 assert (depth:derives G (Eq (Add k d) (Add n Zero))) by (eapply transitivity;[apply symmetry;exact eq|apply symmetry,arithmetic,addition_zero]).
 apply and_intro;[apply zero|apply and_intro;[exact size|]].
 apply and_intro;[eapply ArithmeticBinderPrefixes.first;[exact depth|field st]|apply and_intro;[field st|apply and_intro]].
 - eapply ArithmeticBinderPrefixes.first;[exact depth|field st].
 - exact (ArithmeticOffsetPrefixLookup.identity G _ _ _ _ _ X (ArithmeticTypingOffsetModels.lookup_ready _ _ m) (ArithmeticTypingOffsetInsertion.scope_target _ _ m)).
Defined.
Definition local F0:=And (T.interpretation (F.prefixes F0) (F.target F0)) (world (F.prefixes F0) (F.depth F0) (F.context F0) Zero (F.context F0)).
Lemma local_ren F0 f:rename_formula f (local F0)=local (F.ren f F0).
Proof. unfold local;cbn [rename_formula];rewrite T.interpretation_ren,ArithmeticFusedFutureSibling.world_ren;reflexivity. Qed.
Definition image G F0 i A u V (ready:derives G (local F0)) (H:derives G (F.value F0 i A u V)):
 derives G (J.value (F.source F0) (ck F0) (F.target F0) one (F.arity F0) (F.domain F0) (F.depth F0) (F.context F0) (F.env F0) i A u V).
Proof.
 pose proof (and_left _ _ _ ready) as interp;pose proof (and_right _ _ _ ready) as zero_frame.
 pose proof (T.install G (F.prefixes F0) (F.target F0) (F.depth F0) (F.context F0) u V (and_left _ _ _ interp) ltac:(field H) ltac:(field H) ltac:(field H)) as supported.
 pose proof (T.use _ _ _ _ _ _ _ _ _ _ _ supported ltac:(field zero_frame) ltac:(field zero_frame) ltac:(field zero_frame)) as typed.
 apply and_intro;[field H|apply and_intro;[field H|apply and_intro;[|field H]]].
 eapply ArithmeticBinderPrefixes.first;[apply arithmetic,addition_zero|exact typed].
Defined.
Definition witness G F0 i A (ready:derives G (local F0)) (H:derives G (F.witness F0 i A)):
 derives G (J.witness (F.source F0) (ck F0) (F.target F0) (F.width F0) one (F.arity F0) (F.domain F0) (F.depth F0) (F.context F0) (F.env F0) i A).
Proof. pose proof (push 2 (F.width F0) G _ ready) as HH;unfold raise in HH;rewrite local_ren in HH.
 unfold J.witness,F.witness in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 exact (image _ (F.lift 2 F0) (up 2 i) (up 2 A) (Var 1) (Var 0) (under _ _ _ HH) (here _ _)).
Defined.
Definition base G F0 (ready:derives G (local F0)) (sc:derives G (scoped (ck F0) (F.depth F0) (F.arity F0) (F.env F0)))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.environment (ck F0) (F.depth F0) (F.env F0))) (stored:derives G (F.entries F0)):
 derives G (J.environment (F.source F0) (ck F0) (F.target F0) (F.width F0) one (F.arity F0) (F.domain F0) (F.depth F0) (F.context F0) (F.env F0)).
Proof. apply and_intro;[exact sc|apply and_intro;[exact nf|]].
 pose (b:=syntax_bound (F.source F0));pose proof (push 2 b G _ ready) as HH;unfold raise in HH;rewrite local_ren in HH.
 pose proof (push 2 b G _ stored) as EE;unfold raise in EE;rewrite F.entries_ren in EE.
 apply introduce,imp_intro,imp_intro;eapply (witness _ (F.lift 2 F0) (Var 1) (Var 0));[apply under,under;exact HH|eapply F.accepted;[apply under,under;exact EE|apply under,here|apply here]].
Defined.
End ArithmeticFusedFutureCurrent.
Print Assumptions ArithmeticFusedFutureCurrent.zero_world.
Print Assumptions ArithmeticFusedFutureCurrent.base.

(** Install the computed proper sibling as the newest genuine entry of the
    generated rank-zero beta environment. The late typing observer and the
    prefix output observe the same typing range. The prefix's original
    source need only contain the compact operation outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticJointEnvironment ArithmeticWorkerConstructionSetup ArithmeticWorkerSourceScope ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticOffsetSubstitutionSetup ArithmeticScopeCarrier ArithmeticFixedOriginInterpretation ArithmeticFusedFutureEntry ArithmeticFusedFutureTyping ArithmeticPrefixTypingSupport ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedMixedTelescope ArithmeticFusedMixedSubstitutions ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry.
Module ArithmeticFusedFutureZeroImage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation compact P:=(src (construction P)).
Local Abbreviation ftyping:=ArithmeticFusedFutureTyping.all_prefixes.
Local Abbreviation prefix_out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation os:=ArithmeticTypingOffsetParameters.out_bound.
Local Abbreviation oa:=ArithmeticTypingOffsetParameters.out_aux_bound.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation joined:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation input:=ArithmeticFusedMixedTelescope.inputs.
Local Abbreviation common:=ArithmeticFusedFutureTyping.interpretation.
Local Abbreviation wf:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation tpair:=ArithmeticFusedFutureTyping.support.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition shared Q J:=And (wf Q) (And (conditions J) (And (Le (syntax_bound J) (os Q)) (Le (normal_bound J) (oa Q)))).
Lemma shared_ren Q J f:rename_formula f (shared Q J)=shared (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_parameters f J).
Proof. unfold shared;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,conditions_rename;reflexivity. Qed.
Definition transfer G Q J n D u V d X x Y (M:derives G (shared Q J))
 (S:derives G (sc Q n u)) (T:derives G (sc Q n V)) (U:derives G (ftyping Q J n D u V)) (W:derives G (ArithmeticFusedFutureTyping.possible Q n D u V d X x Y)):
 derives G (typing (prefix_out Q) (Add n d) X x Y).
Proof. assert (MQ:derives G (wf Q)) by (getH M). assert (MJ:derives G (conditions J)) by (getH M).
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Typing [Add n d;X;x;Y]);[getH M|getH M|
 exact (original_model _ _ MJ)|exact (ArithmeticTypingOffsetModels.target_original _ _ MQ)|exact (normal_model _ _ MJ)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ MQ)|].
 eapply (ArithmeticFusedFutureTyping.use _ Q J n D u V d X x Y);[|getH W|getH W|getH W].
 unfold tpair;do 4 (apply and_intro;[first [exact S|exact T|getH W]|]);exact U.
Defined.
Definition to_readout G Q J n D u V (M:derives G (shared Q J)) (S:derives G (sc Q n u)) (T:derives G (sc Q n V))
 (U:derives G (ftyping Q J n D u V)):derives G (ftyping Q (prefix_out Q) n D u V).
Proof. pose (b:=ArithmeticFusedFutureTyping.box Q). pose proof (push 4 b G _ M) as PM;unfold raise in PM;rewrite shared_ren in PM.
 pose proof (push 4 b G _ S) as PS;unfold raise in PS;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in PS. pose proof (push 4 b G _ T) as PT;unfold raise in PT;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in PT.
 pose proof (push 4 b G _ U) as PU;unfold raise in PU;rewrite ArithmeticFusedFutureTyping.all_ren in PU.
 apply introduce,imp_intro;eapply (transfer _ (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (up_parameters 4 J) (up 4 n) (up 4 D) (up 4 u) (up 4 V) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PS|apply under;exact PT|apply under;exact PU|apply here].
Defined.
Definition prior O W N J m k C n D E A u V:=And (ArithmeticFusedSpineExtension.support W N m) (And (conditions O)
 (And (Le (syntax_bound O) m) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (src W)))
 (And (Le (ArithmeticFusedMixedTelescope.get_limit m) (worker_bound (src W))) (And (Le n m) (And (Le (Succ k) m) (And (Le (ext E u) m) (And (Le V m)
 (And (ArithmeticJointEnvironment.environment O (src W) J m Zero k C n D E) (And (ArithmeticFusedSpineImages.images (src W) k E)
 (And (ArithmeticFusedMixedTelescope.context O (Succ k) (ext C A)) (replaced (src W) Zero n E A V)))))))))))).
Definition crossing P W:=And (Le (ArithmeticWorkerConstructionSetup.scope_bound (construction P)) (syntax_bound (src W)))
 (And (Le (syntax_bound (compact P)) (syntax_bound (src W))) (And (Le (normal_bound (compact P)) (normal_bound (src W)))
 (Le (worker_bound (compact P)) (ArithmeticTypingOffsetParameters.src_bound (prefixes P))))).
Definition before G P O W N m k C E A t T u V (M:derives G (initial P)) (H:derives G (joined P t T u V))
 (Y:derives G (prior O W N (target P) m k C (depth P) (context P) E A u V)) (C0:derives G (crossing P W))
 (CL:derives G (classified (target P) Zero (depth P) (context P) V)):
 derives G (input O W N (target P) m k C (depth P) (context P) E A u V).
Proof. pose proof (and_left _ _ _ M) as R;pose proof (and_left _ _ _ R) as AC. pose proof (and_left _ _ _ Y) as LOW.
 assert (LW:derives G (ArithmeticWorkerConstructionSetup.conditions W)) by (getH LOW). pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ W LW) as LO.
 assert (CW:derives G (ArithmeticWorkerConstructionSetup.conditions (construction P))) by (getH AC). pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ CW) as CO.
 assert (IN:derives G (common (prefixes P) (target P))) by (getH R). assert (J:derives G (conditions (target P))) by (getH IN).
 pose proof (and_left _ _ _ H) as HP;pose proof (and_left _ _ _ (and_right _ _ _ H)) as AU.
 assert (SC:derives G (ArithmeticFusedMixedTelescope.scope (src W) (depth P) u)).
 { eapply (ArithmeticModelCarrier.original_fact G (ArithmeticWorkerConstructionSetup.scope_bound (construction P)) (syntax_bound (src W)) (ArithmeticWorkerConstructionSetup.scope_table (construction P)) (syntax_table (src W)) Scope [depth P;u]);[getH C0|exact (ArithmeticWorkerConstructionSetup.scope_model _ _ CW)|exact (original_model _ _ LO)|].
   exact (ArithmeticWorkerSourceScope.replacement _ (compact P) _ _ one (depth P) (env P) t u CO (ArithmeticWorkerConstructionSetup.scope_model _ _ CW) (ArithmeticWorkerConstructionSetup.source_scope_include _ _ CW) (ArithmeticWorkerConstructionSetup.source_scope_cover _ _ CW) ltac:(getH AU) ltac:(getH M)). }
 assert (NO:derives G (ArithmeticHereditaryNormalSyntax.normal (src W) (depth P) u)).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound (compact P)) (normal_bound (src W)) (syntax_bound (compact P)) (syntax_bound (src W)) (syntax_table (compact P)) (syntax_table (src W)) (normal_table (compact P)) (normal_table (src W)) ArithmeticNormalizedProgram.Normal [depth P;u]);[getH C0|getH C0|
 exact (original_model _ _ CO)|exact (original_model _ _ LO)|exact (normal_model _ _ CO)|exact (normal_model _ _ LO)|
 exact (ArithmeticHereditaryNormal.replace_normal _ (compact P) one (depth P) (env P) t u CO ltac:(getH AU) ltac:(getH M))]. }
 unfold input;do 12 (apply and_intro;[getH Y|]);apply and_intro;[exact SC|apply and_intro;[apply and_intro;[getH HP|exact NO]|apply and_intro;[eapply (ArithmeticFusedMixedSubstitutions.rigid _ (target P) (depth P) (context P) u V);[exact J|apply and_intro;getH HP|exact CL]|getH Y]]].
Defined.
Definition support_from_input G P m t T u V (H:derives G (joined P t T u V))
 (B:derives G (Le (worker_bound (compact P)) (ArithmeticTypingOffsetParameters.src_bound (prefixes P))))
 (J0:derives G (shared (prefixes P) (target P))):
 derives G (ArithmeticPrefixTypingSupport.support (prefixes P) m (depth P) (context P) Zero (depth P) (context P) u V).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ H)) as U;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as Z.
 assert (small:forall t v,derives G (replaced (compact P) one (depth P) (env P) t v)->derives G (Le v (ArithmeticTypingOffsetParameters.src_bound (prefixes P)))) by
 (intros t' v R;eapply transitive with (t:=worker_bound (compact P));[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [one;depth P;env P;t';v] 4 R)|exact B]).
 eapply (ArithmeticPrefixTypingSupport.computed _ (prefixes P) m (depth P) (context P) u V);[getH J0|eapply (small t u);getH U|eapply (small T V);getH Z|getH U|getH Z|].
 eapply (to_readout _ (prefixes P) (target P) (depth P) (context P) u V);[exact J0|getH U|getH Z|getH H]. Defined.
Definition support G P W m t T u V (H:derives G (joined P t T u V))
 (C0:derives G (crossing P W)) (J0:derives G (shared (prefixes P) (target P))):
 derives G (ArithmeticPrefixTypingSupport.support (prefixes P) m (depth P) (context P) Zero (depth P) (context P) u V).
Proof. eapply support_from_input;[exact H|getH C0|exact J0]. Defined.
Definition install G P S O W N m k C E A t T u V B (M:derives G (initial P)) (H:derives G (joined P t T u V))
 (Y:derives G (prior O W N (target P) m k C (depth P) (context P) E A u V)) (C0:derives G (crossing P W)) (J0:derives G (shared (prefixes P) (target P)))
 (CL:derives G (classified (target P) Zero (depth P) (context P) V))
 (LK:derives G (lookup O (ext C A) Zero B)) (SH:derives G (ArithmeticFusedMixedTelescope.shift O A B)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness S (prefixes P) (src W) m Zero (Succ k) (ext C A) (depth P) (context P) Zero (depth P) (context P) (ext E u) Zero B).
Proof. pose proof (before _ P O W N m k C E A t T u V M H Y C0 CL) as T0.
 pose proof (ArithmeticFusedMixedTelescope.worker _ O W N (target P) m k C (depth P) (context P) E A u V T0) as MK.
 pose proof (and_left _ _ _ H) as HP;pose proof (and_left _ _ _ (and_right _ _ _ H)) as U;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as Z.
 assert (BU:derives G (Le u m)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G GExtend E u)|getH Y]).
 eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro _ S (prefixes P) (src W) m Zero (Succ k) (ext C A) (depth P) (context P) Zero (depth P) (context P) (ext E u) Zero B u V);[exact BU|getH Y|].
 apply and_intro.
 - eapply ArithmeticHereditaryConstructors.get_zero;[exact (worker_model _ _ MK)|eapply ArithmeticFusedMixedTelescope.get_room;[getH Y|getH Y|apply zero|exact BU]].
 - apply and_intro.
   + eapply (ArithmeticFusedMixedTelescope.shifted _ O W N (target P) m k C (depth P) (context P) E A u V Zero B A V);[exact T0|exact LK|exact SH|getH Y].
   + apply and_intro.
     * exact (support G P W m t T u V H C0 J0).
     * apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (ArithmeticFusedMixedTelescope.no_head _ O W N (target P) m k C (depth P) (context P) E A u V T0)|apply here].
Defined.
End ArithmeticFusedFutureZeroImage.
Print Assumptions ArithmeticFusedFutureZeroImage.support_from_input.
Print Assumptions ArithmeticFusedFutureZeroImage.install.

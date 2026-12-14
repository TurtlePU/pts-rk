(** Recover the shifted copy of the retained original body and both scope
    guards from its normal derivation, the old lifted worker run, and the real
    sequential substitution. All extra carriers are elementary in the source
    observer and the common data envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticSubstitutionModelRecovery ArithmeticWorkerBodyZeroOutputs ArithmeticFusedSpineTyping ArithmeticFusedSpineDuplicate ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram
 ArithmeticModelCarrier ArithmeticAuxiliaryScope ArithmeticWorkerBodyRankOneOrigin ArithmeticJointApplicationBounds ArithmeticFusedZeroSelection ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
 ArithmeticOriginalModelExistence ArithmeticShiftEnvelopes ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticShiftOutputSyntax ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticDiscreteOrder.
Module ArithmeticFusedSpineTrace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation aux:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation range:=ArithmeticWorkerConstructionSyntax.range_bound.
Local Abbreviation cw P:=(ArithmeticHereditaryNaturalitySetup.completion_bound (aux P)).
Local Abbreviation ct P:=(ArithmeticHereditaryNaturalitySetup.completion_table (aux P)).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation trace:=ArithmeticFusedSpineTyping.trace.
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation syntax N op xs:=(ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) op xs).
Local Abbreviation work N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition shifted_size O:=ArithmeticShiftEnvelopes.limit (syntax_bound O).
Definition data O m:=ArithmeticFusedZeroSelection.sum [shifted_size O;m;fresh].
Definition resources I P N O m:=And (ArithmeticFusedSpineDuplicate.comparison P N) (And (ArithmeticIdentityReplaceSetup.conditions I) (And (conditions O)
 (And (Le (syntax_bound O) (ArithmeticIdentityReplaceSetup.syntax_bound I)) (And (Le (normal_bound O) (ArithmeticIdentityReplaceSetup.normal_bound I))
 (And (Le (syntax_bound (src P)) (syntax_bound N)) (And (Le (shifted_size O) (range P)) (And (Le (shifted_size O) (cw P))
 (Le (ArithmeticSubstitutionModelRecovery.size (data O m)) (syntax_bound N))))))))).
Definition input P O N m k n F u t v y:=And (normal O (Succ k) t) (And (Le (invoke Scope [Succ k;t]) (syntax_bound O))
 (And (Le (invoke Scope [Succ k;fresh]) (syntax_bound N)) (And (ArithmeticHereditaryNormalSyntax.environment (src P) (Succ n) (Ext F fresh))
 (And (replaced (src P) Zero (Succ n) (Ext F fresh) t v) (And (normal N n u) (And (work N SubstituteForm [Zero;Zero;n;v;u;y])
 (And (Le (Succ k) m) (And (Le n m) (And (Le u m) (Le v m)))))))))).
Lemma shifted_size_ren O g:rename_term g (shifted_size O)=shifted_size (rename_parameters g O).
Proof. unfold shifted_size;rewrite ArithmeticShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma data_ren O m g:rename_term g (data O m)=data (rename_parameters g O) (rename_term g m).
Proof. unfold data,ArithmeticFusedZeroSelection.sum;cbn [fold_right rename_term];rewrite shifted_size_ren;reflexivity. Qed.
Lemma resources_ren I P N O m g:rename_formula g (resources I P N O m)=resources (upI g I) (upP g P) (rename_parameters g N) (rename_parameters g O) (rename_term g m).
Proof. unfold resources;cbn [rename_formula];rewrite ArithmeticFusedSpineTyping.cmp_ren,ArithmeticIdentityReplaceSetup.conditions_rename,conditions_rename,
 shifted_size_ren,ArithmeticWorkerConstructionSyntax.range_bound_rename,ArithmeticSubstitutionModelRecovery.size_rename,data_ren;reflexivity. Qed.
Lemma input_ren P O N m k n F u t v y g:rename_formula g (input P O N m k n F u t v y)=input (upP g P) (rename_parameters g O) (rename_parameters g N)
 (rename_term g m) (rename_term g k) (rename_term g n) (rename_term g F) (rename_term g u) (rename_term g t) (rename_term g v) (rename_term g y).
Proof. unfold input;cbn [rename_formula];rewrite !ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticCallSyntax.invoke_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename,replaced_rename,ArithmeticHereditaryFacts.fact_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma zero_data_sub S R d n t u g:subst_formula g (ArithmeticWorkerBodyZeroOutputs.data S R d n t u)=ArithmeticWorkerBodyZeroOutputs.data
 (subst_term g S) (subst_term g R) (subst_term g d) (subst_term g n) (subst_term g t) (subst_term g u).
Proof. unfold ArithmeticWorkerBodyZeroOutputs.data;cbn [subst_formula];rewrite ArithmeticSubstitutionModelRecovery.size_subst,!ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma identity_normal_sub q I n t g:subst_formula g (ArithmeticIdentityReplaceSyntax.normal q I n t)=ArithmeticIdentityReplaceSyntax.normal q
 (ArithmeticIdentityReplaceSetup.subst_parameters g I) (subst_term g n) (subst_term g t).
Proof. unfold ArithmeticIdentityReplaceSyntax.normal;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma work_sub T z op xs g:subst_formula g (ArithmeticHereditaryFacts.fact T z op xs)=ArithmeticHereditaryFacts.fact (subst_term g T) (subst_term g z) op (map (subst_term g) xs).
Proof. unfold ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma trace_sub I P N k n F u t h v y ds dy g:subst_formula g (trace I P N k n F u t h v y ds dy)=
 trace (ArithmeticIdentityReplaceSetup.subst_parameters g I) (ArithmeticWorkerConstructionSetup.subst_parameters g P) (subst_parameters g N) (subst_term g k)
 (subst_term g n) (subst_term g F) (subst_term g u) (subst_term g t) (subst_term g h) (subst_term g v) (subst_term g y) (subst_term g ds) (subst_term g dy).
Proof. unfold trace;cbn [subst_formula];rewrite identity_normal_sub,ArithmeticWorkerConstructionSyntax.shifted_subst,
 ArithmeticWorkerConstructionSyntax.range_bound_subst,!zero_data_sub,replaced_subst,work_sub,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition witness I P N O m k n F u t v y:=BEx (shifted_size O)
 (trace (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term k) (shift_term n) (shift_term F) (shift_term u) (shift_term t)
 (Var 0) (shift_term v) (shift_term y) (shift_term (data O m)) (shift_term (data O m))).
Lemma witness_ren I P N O m k n F u t v y g:rename_formula g (witness I P N O m k n F u t v y)=
 witness (upI g I) (upP g P) (rename_parameters g N) (rename_parameters g O) (rename_term g m) (rename_term g k) (rename_term g n) (rename_term g F)
 (rename_term g u) (rename_term g t) (rename_term g v) (rename_term g y).
Proof. unfold witness,BEx;cbn [rename_formula rename_term lift_rename];rewrite ArithmeticFusedSpineTyping.trace_ren,ArithmeticIdentityReplaceSetup.parameters_shift,
 ArithmeticWorkerConstructionSetup.parameters_shift,parameters_shift,!rename_shift,shifted_size_ren,data_ren;reflexivity. Qed.
Definition pack G I P N O m k n F u t h v y (B:derives G (Le h (shifted_size O))) (T:derives G (trace I P N k n F u t h v y (data O m) (data O m))):derives G (witness I P N O m k n F u t v y).
Proof. eapply (ex_intro _ _ h);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite instantiate_shift_term,trace_sub,ArithmeticIdentityReplaceSetup.parameters_inst,
 ArithmeticWorkerConstructionSetup.parameters_inst,parameters_inst,!instantiate_shift_term;apply and_intro;[exact B|exact T]. Defined.
Definition source_scope G O k t (M:derives G (conditions O)) (T:derives G (normal O (Succ k) t)) (B:derives G (Le (invoke Scope [Succ k;t]) (syntax_bound O))):derives G (syntax O Scope [Succ k;t]).
Proof. eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound O) (syntax_bound O) (syntax_bound O));[apply reflexive|exact (original_model _ _ M)|exact (original_model _ _ M)|exact (normal_model _ _ M)|exact T|exact B]. Defined.
Definition shifted G I P N O m k n F u t v y Z h (R:derives G (resources I P N O m)) (H:derives G (input P O N m k n F u t v y))
 (MZ:derives G (model (shifted_size O) Z (Succ (shifted_size O)))) (SH:derives G (ArithmeticCheckerFacts.fact Z (Succ (shifted_size O)) Shift [Succ Zero;t;h])):
 derives G (witness I P N O m k n F u t v y).
Proof.
 assert (CP:derives G (ArithmeticFusedSpineDuplicate.comparison P N)) by (get R). assert (MP:derives G (ArithmeticWorkerConstructionSetup.conditions P)) by (get CP).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (get R). assert (MO:derives G (conditions O)) by (get R). assert (MN:derives G (conditions N)) by (get CP).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MW. pose proof (ArithmeticWorkerConstructionSetup.transport_conditions _ _ MP) as MA.
 assert (BO:derives G (Le (shifted_size O) (syntax_bound N))) by (eapply transitive with (t:=cw P);[get R|get CP]).
 assert (BD:derives G (Le h (shifted_size O))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Shift [Succ Zero;t;h] 2 SH)).
 assert (NEW:derives G (work N SubstituteForm [Zero;Zero;n;v;u;y])) by (get H).
 assert (OLD:derives G (replaced (src P) Zero (Succ n) (Ext F fresh) t v)) by (get H).
 pose proof (ArithmeticHereditaryNormal.replace_normal G (src P) Zero (Succ n) (Ext F fresh) t v MW OLD ltac:(get H)) as NV.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G (src P) (Succ n) v MW
 (ArithmeticJointApplicationBounds.worker_field G (src P) Replace [Zero;Succ n;Ext F fresh;t;v] 1 OLD) (ArithmeticJointApplicationBounds.worker_field G (src P) Replace [Zero;Succ n;Ext F fresh;t;v] 4 OLD) NV) as SV.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G N n u MN (ArithmeticJointApplicationBounds.worker_field G N SubstituteForm [Zero;Zero;n;v;u;y] 2 NEW)
 (ArithmeticJointApplicationBounds.worker_field G N SubstituteForm [Zero;Zero;n;v;u;y] 4 NEW) ltac:(get H)) as SU.
 assert (SF:derives G (syntax N Scope [Succ k;fresh])).
 { eapply (ArithmeticScopeConstructors.leaf G true _ _ _ Zero Zero);[exact (original_model _ _ MN)|eapply ArithmeticNumericConstructors.zero;[exact (original_model _ _ MN)|eapply and_left;exact (capacities _ _ MN)]|apply ArithmeticSuccessorDeductions.successor_monotone,zero|get H]. }
 pose proof (source_scope _ O k t MO ltac:(get H) ltac:(get H)) as S0.
 pose proof (ArithmeticShiftOutputScope.output_scope G (syntax_bound O) (syntax_table O) (shifted_size O) Z (Succ k) (Succ Zero) t h (original_model _ _ MO) MZ (reflexive _ _) (ArithmeticSuccessorDeductions.successor_monotone G _ _ (zero G k)) S0 SH) as HS.
 assert (DM:derives G (Le m (data O m))) by (unfold data;ArithmeticFusedZeroSelection.pick).
 eapply (pack _ _ _ _ _ _ _ _ _ _ _ h);[exact BD|]. unfold trace.
 apply and_intro;[eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound O) (ArithmeticIdentityReplaceSetup.normal_bound I) (syntax_bound O) (ArithmeticIdentityReplaceSetup.syntax_bound I)
 (syntax_table O) (ArithmeticIdentityReplaceSetup.syntax_table I) (normal_table O) (ArithmeticIdentityReplaceSetup.normal_table I) ArithmeticNormalizedProgram.Normal);
 [get R|get R|exact (original_model _ _ MO)|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (normal_model _ _ MO)|exact (ArithmeticIdentityReplaceSetup.normal_model _ _ MI)|get H]|].
 apply and_intro;[eapply (ArithmeticModelCarrier.original_fact G (shifted_size O) (cw P) Z (ct P));[get R|exact MZ|exact (ArithmeticHereditaryNaturalitySetup.completion_model _ _ MA)|exact SH]|].
 apply and_intro;[eapply transitive;[exact BD|get R]|].
 apply and_intro;[|apply and_intro;[exact OLD|apply and_intro;[|exact NEW]]].
 - unfold ArithmeticWorkerBodyZeroOutputs.data;apply and_intro;[get R|apply and_intro].
   + eapply (ArithmeticModelCarrier.original_fact G (shifted_size O) (syntax_bound N) Z (syntax_table N));[exact BO|exact MZ|exact (original_model _ _ MN)|exact HS].
   + apply and_intro;[exact SF|apply and_intro;[eapply transitive;[get H|exact DM]|apply and_intro;[eapply transitive;[exact BD|unfold data;ArithmeticFusedZeroSelection.pick]|unfold data;ArithmeticFusedZeroSelection.pick]]].
 - unfold ArithmeticWorkerBodyZeroOutputs.data;apply and_intro;[get R|apply and_intro].
   + eapply (ArithmeticModelCarrier.original_fact G (syntax_bound (src P)) (syntax_bound N) (syntax_table (src P)) (syntax_table N));[get R|exact (original_model _ _ MW)|exact (original_model _ _ MN)|exact SV].
   + apply and_intro;[exact SU|do 2 (apply and_intro;[eapply transitive;[get H|exact DM]|]);eapply transitive;[get H|exact DM]].
Defined.
Definition with_table G I P N O m k n F u t v y Z (R:derives G (resources I P N O m)) (H:derives G (input P O N m k n F u t v y))
 (MZ:derives G (model (shifted_size O) Z (Succ (shifted_size O)))):derives G (witness I P N O m k n F u t v y).
Proof.
 assert (MO:derives G (conditions O)) by (get R). pose proof (source_scope _ O k t MO ltac:(get H) ltac:(get H)) as SC.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite resources_ren in PR.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_ren in PH.
 pose proof (renaming _ _ Datatypes.S MZ) as PZ;rewrite ArithmeticCheckerFacts.model_rename,shifted_size_ren in PZ.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G (syntax_bound O) (syntax_table O) (shifted_size O) Z (Succ k) (Succ Zero) t (original_model _ _ MO) MZ (reflexive _ _) (ArithmeticSuccessorDeductions.successor_monotone G _ _ (zero G k)) SC)|].
 unfold shift_formula;rewrite witness_ren.
 eapply (shifted _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S O) (shift_term m)
 (shift_term k) (shift_term n) (shift_term F) (shift_term u) (shift_term t) (shift_term v) (shift_term y) (shift_term Z) (Var 0));
 [apply under;exact PR|apply under;exact PH|apply under;exact PZ|].
 rewrite <-(shifted_size_ren O Datatypes.S). do 2 eapply and_right;apply here.
Defined.
Definition construct G I P N O m k n F u t v y (R:derives G (resources I P N O m)) (H:derives G (input P O N m k n F u t v y)):
 derives G (witness I P N O m k n F u t v y).
Proof.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite resources_ren in PR.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_ren in PH.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (shifted_size O) (Succ (shifted_size O)))|]. unfold shift_formula;rewrite witness_ren.
 eapply (with_table _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S O) (shift_term m)
 (shift_term k) (shift_term n) (shift_term F) (shift_term u) (shift_term t) (shift_term v) (shift_term y) (Var 0));[apply under;exact PR|apply under;exact PH|].
 rewrite <-(shifted_size_ren O Datatypes.S). eapply and_right;apply here.
Defined.
End ArithmeticFusedSpineTrace.
Print Assumptions ArithmeticFusedSpineTrace.construct.

(** Construct the two sequential zero-rank calls for an exposed body and
    codomain. A zero-sorted argument classifier in the existing typing
    observer excludes a lambda argument in all worker observers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSpineAdvance ArithmeticFusedMixedAdvance ArithmeticFusedSpineReplay ArithmeticFusedSpineOrigin ArithmeticFusedSpineComparison ArithmeticFusedSpineHead
 ArithmeticFusedSpineExtension ArithmeticFusedSpineTelescope ArithmeticFusedMixedTelescope ArithmeticFusedZeroApplication ArithmeticFusedRetainedLambda
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroVisibleBudget ArithmeticWorkerBodyAtomicResult ArithmeticWorkerBodyRankOneResult ArithmeticNormalizedProgram
 ArithmeticWorkerConstructionSetup ArithmeticJointEnvironment ArithmeticJointApplicationAssembly ArithmeticSupportedLiftResult ArithmeticUniformRawReplacement
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticClauseRenaming ArithmeticFusedSpineStep
 ArithmeticFusedZeroReentry ArithmeticPolynomialWorkerScope ArithmeticRawNormalRecoverySyntax ArithmeticCallSyntax.
Module ArithmeticFusedMixedSubstitutions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation sf N n t u v:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) SubstituteForm [Zero;Zero;n;t;u;v]).
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation mapenv:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation env:=ArithmeticJointEnvironment.environment.
Local Abbreviation earlier:=ArithmeticFusedSpineAdvance.earlier.
Local Abbreviation found:=ArithmeticFusedSpineAdvance.found.
Local Abbreviation resource:=ArithmeticFusedSpineAdvance.resource.
Local Abbreviation allowance:=ArithmeticFusedMixedAdvance.allowance.
Local Abbreviation rawsize:=ArithmeticUniformRawReplacement.size.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition calls N n t C u y Y:=And (sf N n t u y) (sf N n C u Y).
Definition both N m n t C u:=exists_block 2 (code m) (calls (up_parameters 2 N) (up 2 n) (up 2 t) (up 2 C) (up 2 u) (Var 1) (Var 0)).
Lemma calls_ren N n t C u y Y g:rename_formula g (calls N n t C u y Y)=calls (rename_parameters g N) (rename_term g n) (rename_term g t) (rename_term g C)
 (rename_term g u) (rename_term g y) (rename_term g Y).
Proof. unfold calls;cbn [rename_formula];rewrite !ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma both_ren N m n t C u f:rename_formula f (both N m n t C u)=both (rename_parameters f N) (rename_term f m) (rename_term f n) (rename_term f t)
 (rename_term f C) (rename_term f u).
Proof. unfold both;rewrite ArithmeticBoundedClauseSyntax.block_rename,calls_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename,
 ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition pack G N m n t C u y Y (BY:derives G (Le y (code m))) (BC:derives G (Le Y (code m))) (B:derives G (sf N n t u y))
 (T:derives G (sf N n C u Y)):derives G (both N m n t C u).
Proof. unfold both;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>Y|_=>y end));
 [intros [|[|i]] Hi;try lia;assumption|]. unfold calls,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;cbn [map subst_term];unfold up_parameters,rename_parameters;cbn [map_parameters worker_table worker_bound];fold (up 2 (worker_table N)) (up 2 (worker_bound N));rewrite !ArithmeticLocalAssignments.assign_up;apply and_intro;assumption. Defined.
Definition second G N m n t C u y (BY:derives G (Le y (code m))) (B:derives G (sf N n t u y))
 (S:derives G (ArithmeticWorkerBodyAtomicResult.produced N m Zero n C u)):derives G (both N m n t C u).
Proof.
 pose proof (renaming _ _ Datatypes.S BY) as PY;cbn [rename_formula] in PY;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in PY.
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite ArithmeticHereditaryFacts.fact_rename in PB.
 eapply ex_elim;[exact S|]. unfold shift_formula;rewrite both_ren.
 eapply (pack _ (rename_parameters Datatypes.S N) _ _ _ _ _ (shift_term y) (Var 0));[apply under;exact PY|unfold shift_term;rewrite <-ArithmeticWorkerBodyRankOneResult.code_rename;eapply and_left;apply here|apply under;exact PB|eapply and_left;eapply and_right;apply here].
Defined.
Definition pair G N m n t C u (A:derives G (ArithmeticWorkerBodyAtomicResult.source N m Zero n t u)) (B:derives G (ArithmeticWorkerBodyAtomicResult.source N m Zero n C u)):
 derives G (both N m n t C u).
Proof.
 pose proof (renaming _ _ Datatypes.S (ArithmeticWorkerBodyAtomicResult.total _ _ _ _ _ _ _ B)) as P;rewrite ArithmeticWorkerBodyAtomicResult.produced_rename in P.
 eapply ex_elim;[exact (ArithmeticWorkerBodyAtomicResult.total _ _ _ _ _ _ _ A)|]. unfold shift_formula;rewrite both_ren.
 eapply (second _ (rename_parameters Datatypes.S N) _ _ _ _ _ (Var 0));[unfold shift_term;rewrite <-ArithmeticWorkerBodyRankOneResult.code_rename;eapply and_left;apply here|eapply and_left;eapply and_right;apply here|apply under;exact P].
Defined.
Definition bare O P Q m (f:nat->term):=let K:=src P in And (mapenv K (f 4) (f 5))
 (And (ArithmeticFusedSpineTelescope.context O (f 0) (f 1))
 (And (env O K Q m Zero (f 0) (f 1) (f 2) (f 3) (f 4)) (And (typed Q (f 2) (f 3) (f 6) (f 11)) (Not (lambda (f 6)))))).
Lemma bare_ren O P Q m f g:rename_formula g (bare O P Q m f)=bare (rename_parameters g O) (ArithmeticWorkerConstructionSetup.rename_parameters g P) (rename_parameters g Q) (rename_term g m) (ArithmeticFusedSpineStep.move g f).
Proof. unfold bare,ArithmeticFusedSpineTelescope.context,Not;cbn [rename_formula];rewrite ArithmeticSupportedLiftResult.shifted_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticJointEnvironment.environment_rename,ArithmeticFusedCompactVariableOrigin.typed_ren,lambda_rename;reflexivity. Qed.
Lemma allowance_ren K Q N m g:rename_formula g (allowance K Q N m)=allowance (rename_parameters g K) (rename_parameters g Q) (rename_parameters g N) (rename_term g m).
Proof. unfold allowance;cbn [rename_formula];rewrite conditions_rename,ArithmeticFusedZeroReentry.reserve_rename,ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition rigid G Q n D u X (MQ:derives G (conditions Q)) (U:derives G (typed Q n D u X)) (C:derives G (classified Q Zero n D X)):derives G (Not (lambda u)).
Proof. apply imp_intro;eapply (ArithmeticFusedRetainedLambda.contradiction _ Q n D u X);[apply under;exact MQ|apply under;exact U|apply under;exact C|apply here]. Defined.
Definition produce G I P O Q N T w m f a b c (R:derives G (resource I P O N N T w m f)) (OLD:derives G (earlier O P T w f))
 (H:derives G (bare O P Q m f)) (F:derives G (found O P f a b c)) (Z:derives G (allowance (src P) Q N m))
 (small:derives G (ArithmeticWorkerBodyAtomicResult.reserve N m)) (SL:derives G (Le (lam (f 9) (f 10)) (rawsize w))) (PL:derives G (Le (pi (f 11) (f 12)) (rawsize w))):
 derives G (both N m (f 2) (f 10) (f 12) (f 6)).
Proof.
 pose (K:=src P).
 assert (CP:derives G (ArithmeticFusedSpineComparison.resources I P N K m (f 2) (f 6))) by (get R).
 assert (HP:derives G (ArithmeticFusedSpineHead.room N K m)) by (get CP).
 assert (MK:derives G (conditions K)) by (get HP). assert (MN:derives G (conditions N)) by (get HP).
 assert (M:derives G (ArithmeticFusedSpineExtension.support P N m)) by (get R).
 assert (E:derives G (ArithmeticFusedSpineExtension.state K (f 2) (f 0) (f 4))) by (get OLD).
 assert (B:derives G (ArithmeticFusedZeroVisibleBudget.fields w (f 2) (f 0) (f 4) (f 7) (f 8))) by (get OLD).
 assert (bn:derives G (Le (f 2) m)) by (eapply transitive with (t:=w);[get B|get R]).
 assert (bu:derives G (Le (f 6) m)) by (eapply transitive with (t:=ext (f 4) (f 6));[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|get R]).
 assert (bw:derives G (Le m (worker_bound K))) by (eapply transitive with (t:=ArithmeticFusedSpineTelescope.get_limit m);
 [exact (ArithmeticCallBounds.call_field G (slot EnvGet) [m;m;m] 0)|get R]).
 pose proof (ArithmeticFusedMixedTelescope.sibling _ K Q m (f 2) (f 3) (f 6) (f 11) MK ltac:(get Z) ltac:(get Z) ltac:(get Z) bn bu ltac:(get H)) as U.
 pose proof (ArithmeticHereditaryNormalOperations.lifted_normal _ K (f 2) (f 4) (f 5) MK (transitive _ _ _ _ bn bw) ltac:(get R) ltac:(get E) ltac:(get H)) as EN.
 assert (up_normal:forall n t,derives G (normal K n t)->derives G (normal N n t)) by
 (intros n t X;eapply (ArithmeticJointApplicationAssembly.normal_fact _ K N ArithmeticNormalizedProgram.Normal);[exact MK|exact MN|get HP|get M|exact X]).
 assert (out:forall h v,derives G (replaced K Zero (Succ (f 2)) (ext (f 5) (unary TVar Zero)) h v)->derives G (normal N (Succ (f 2)) v)) by
 (intros h v X;apply up_normal;eapply ArithmeticHereditaryNormal.replace_normal;[exact MK|exact X|exact EN]).
 assert (atom:derives G (ArithmeticNormalizedFacts.fact (normal_table N) (Succ (normal_bound N)) ArithmeticNormalizedProgram.AtomicNormal [f 2;f 6])) by
 (eapply ArithmeticFusedZeroApplication.normal_nonlambda;[exact MN|apply up_normal;do 2 eapply and_right;exact U|get H]).
 assert (assign:forall v,derives G (normal N (Succ (f 2)) v)->derives G (Le v m)->derives G (ArithmeticWorkerBodyAtomicResult.source N m Zero (f 2) v (f 6))).
 { intros v nv bv;unfold ArithmeticWorkerBodyAtomicResult.source;do 7 (apply and_intro;[first [exact MN|exact small|apply zero|exact bn|exact bv|exact bu|exact nv]|]);exact atom. }
 apply pair.
 - apply assign;[eapply (out b);get F|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply transitive;[exact SL|get R]]].
 - apply assign;[eapply (out c);get F|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply transitive;[exact PL|get R]]].

Defined.
End ArithmeticFusedMixedSubstitutions.
Print Assumptions ArithmeticFusedMixedSubstitutions.produce.

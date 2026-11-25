(** Extension of a flat, zero-rank substitution environment with independent
    observers for worker facts and auxiliary typings. The target context is
    fixed. Repeated extension retains the same two tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticJointEnvironment ArithmeticJointStructuralCases ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticScopeCarrier
 ArithmeticLookupScope ArithmeticLookupViews ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedRetainedLambda ArithmeticFusedSpineImages ArithmeticFusedSpineExtension
 ArithmeticFusedZeroReentry ArithmeticUniformRawReplacement ArithmeticPolynomialWorkerScope ArithmeticRawNormalRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.
Module ArithmeticFusedMixedTelescope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Ext:=(binary GExtend).
Definition get_limit m:=query EnvGet [m;m;m].
Definition scope K n u:=ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Scope [n;u].
Definition context O k C:=ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Context [k;C].
Definition shift K t s:=ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Shift [Zero;t;s].
Definition field K Q n D u X:=And (typing Q n D u X) (ArithmeticHereditaryNormalSyntax.normal K n u).
Lemma field_ren K Q n D u X g:rename_formula g (field K Q n D u X)=field (rename_parameters g K) (rename_parameters g Q)
 (rename_term g n) (rename_term g D) (rename_term g u) (rename_term g X).
Proof. unfold field;cbn [rename_formula];rewrite typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Definition lookup_scope K n B:=ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) ArithmeticCheckerProgram.Scope [n;B].
Definition lookup_point O K n C i B:=Imp (ArithmeticTypedEnvironmentSyntax.lookup O C i B) (lookup_scope K n B).
Definition lookup_scopes O K n C:=alls 2 (syntax_bound O)
 (lookup_point (up_parameters 2 O) (up_parameters 2 K) (up 2 n) (up 2 C) (Var 1) (Var 0)).
Lemma lookup_point_ren O K n C i B f:rename_formula f (lookup_point O K n C i B)=lookup_point (rename_parameters f O) (rename_parameters f K)
 (rename_term f n) (rename_term f C) (rename_term f i) (rename_term f B).
Proof. unfold lookup_point,lookup_scope;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma lookup_point_sub O K n C i B f:subst_formula f (lookup_point O K n C i B)=lookup_point (subst_parameters f O) (subst_parameters f K)
 (subst_term f n) (subst_term f C) (subst_term f i) (subst_term f B).
Proof. unfold lookup_point,lookup_scope;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lookup_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma lookup_scopes_ren O K n C f:rename_formula f (lookup_scopes O K n C)=lookup_scopes (rename_parameters f O) (rename_parameters f K) (rename_term f n) (rename_term f C).
Proof. unfold lookup_scopes;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,lookup_point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma lookup_scopes_sub O K n C f:subst_formula f (lookup_scopes O K n C)=lookup_scopes (subst_parameters f O) (subst_parameters f K) (subst_term f n) (subst_term f C).
Proof. unfold lookup_scopes;rewrite ArithmeticUniversalBlocks.block_subst,lookup_point_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma lookup_scopes_bounded O K n C:bounded (lookup_scopes O K n C).
Proof. apply alls_bounded,bounded_imp;apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition lookup_scope_use G O K n C i B (H:derives G (lookup_scopes O K n C)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i B)):
 derives G (lookup_scope K n B).
Proof.
 pose (a:=fun j=>match j with 0=>B|_=>i end).
 assert (BD:forall j,j<2->derives G (Le (a j) (syntax_bound O))).
 { intros [|[|j]] hj;try lia;unfold a;apply ArithmeticDiscreteOrder.reflects;
   [exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;B] 2 LK)|exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;B] 1 LK)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (syntax_bound O) _ a BD H) as P.
 rewrite lookup_point_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in P;cbn [subst_term a] in P;exact (imp_elim _ _ _ P LK).
Defined.
Definition inputs_for (mode:bool) O P N Q m k C n D E A u X:=let K:=src P in
 And (ArithmeticFusedSpineExtension.support P N m) (And (conditions O)
 (And (Le (syntax_bound O) m) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound K))
 (And (Le (get_limit m) (worker_bound K)) (And (Le n m) (And (Le (Succ k) m) (And (Le (Ext E u) m) (And (Le X m)
 (And (ArithmeticJointEnvironment.environment O K Q m Zero k C n D E) (And (ArithmeticFusedSpineImages.images K k E)
 (And (if mode then lookup_scopes O K (Succ k) (Ext C A) else context O (Succ k) (Ext C A)) (And (scope K n u) (And (field K Q n D u X)
 (And (Not (lambda u)) (replaced K Zero n E A X))))))))))))))).
Definition output O K Q m k C n D E A u i B:=ArithmeticJointEnvironment.witness O K Q m Zero (Succ k) (Ext C A) n D (Ext E u) i B.
Lemma support_ren P N m g:rename_formula g (ArithmeticFusedSpineExtension.support P N m)=
 ArithmeticFusedSpineExtension.support (ArithmeticWorkerConstructionSetup.rename_parameters g P) (rename_parameters g N) (rename_term g m).
Proof. unfold ArithmeticFusedSpineExtension.support;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,conditions_rename,
 ArithmeticFusedZeroReentry.reserve_rename,ArithmeticUniformRawReplacement.data_limit_rename;reflexivity. Qed.
Lemma inputs_ren_for mode O P N Q m k C n D E A u X g:rename_formula g (inputs_for mode O P N Q m k C n D E A u X)=inputs_for mode (rename_parameters g O)
 (ArithmeticWorkerConstructionSetup.rename_parameters g P) (rename_parameters g N) (rename_parameters g Q) (rename_term g m) (rename_term g k) (rename_term g C) (rename_term g n)
 (rename_term g D) (rename_term g E) (rename_term g A) (rename_term g u) (rename_term g X).
Proof. destruct mode;unfold inputs_for,context,scope,Not;cbn [rename_formula];rewrite support_ren,conditions_rename,ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticJointEnvironment.environment_rename,ArithmeticFusedSpineImages.images_ren,!ArithmeticCheckerFacts.fact_rename,
 field_ren,lambda_rename,replaced_rename,!ArithmeticBinaryConstructors.binary_rename;try rewrite lookup_scopes_ren;reflexivity. Qed.
Lemma output_ren O K Q m k C n D E A u i B g:rename_formula g (output O K Q m k C n D E A u i B)=output (rename_parameters g O)
 (rename_parameters g K) (rename_parameters g Q) (rename_term g m) (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g D)
 (rename_term g E) (rename_term g A) (rename_term g u) (rename_term g i) (rename_term g B).
Proof. unfold output;rewrite ArithmeticJointEnvironment.witness_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition worker_for mode G O P N Q m k C n D E A u X (H:derives G (inputs_for mode O P N Q m k C n D E A u X)):derives G (conditions (src P)).
Proof. assert (S:derives G (ArithmeticFusedSpineExtension.support P N m)) by (get H). eapply ArithmeticWorkerConstructionSetup.source_conditions;get S. Defined.
Definition base_state_for mode G O P N Q m k C n D E A u X (H:derives G (inputs_for mode O P N Q m k C n D E A u X)):derives G (ArithmeticFusedSpineExtension.state (src P) n k E).
Proof. assert (S:derives G (ArithmeticJointEnvironment.environment O (src P) Q m Zero k C n D E)) by (get H).
 apply and_intro;[get S|get S]. Defined.
Definition no_head_for mode G O P N Q m k C n D E A u X (H:derives G (inputs_for mode O P N Q m k C n D E A u X)):derives G (Not (lambda u)).
Proof. get H. Defined.
Definition get_room G K m F i v (R:derives G (Le (get_limit m) (worker_bound K))) (B:derives G (Le F m)) (I:derives G (Le i m)) (V:derives G (Le v m)):
 derives G (Le (query EnvGet [F;i;v]) (worker_bound K)).
Proof. eapply transitive;[|exact R];unfold get_limit,query;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact B|apply ArithmeticStructuralCallBounds.pair_monotone;[exact I|apply ArithmeticStructuralCallBounds.pair_monotone;[exact V|apply reflexive]]]. Defined.
Definition source_scope_for mode G O P N Q m k C n D E A u X i B
 (H:derives G (inputs_for mode O P N Q m k C n D E A u X))
 (LK:derives G (lookup O (Ext C A) i B)):derives G (scope (src P) (Succ k) B).
Proof. destruct mode.
 - eapply lookup_scope_use;[get H|exact LK].
 - eapply ArithmeticLookupScope.scope_lookup;
   [get H|exact (original_model _ _ ltac:(get H))|exact (original_model _ _ (worker_for false _ O P N Q m k C n D E A u X H))|get H|exact LK].
Defined.
Definition shifted_for mode G O P N Q m k C n D E A u X i B t v (H:derives G (inputs_for mode O P N Q m k C n D E A u X))
 (LK:derives G (lookup O (Ext C A) i B)) (SH:derives G (shift O t B)) (R:derives G (replaced (src P) Zero n E t v)):
 derives G (replaced (src P) Zero n (Ext E u) B v).
Proof.
 pose proof (worker_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as MK. assert (MO:derives G (conditions O)) by (get H).
 assert (HR:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (src P)))) by (get H).
 eapply and_right;eapply (ArithmeticFusedSpineExtension.local _ P N m n k E u t v B);
 [get H|exact (base_state_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)|exact R| |get H| | |get H|get H|get H|].
 - eapply ArithmeticScopeCarrier.lift_fact;[exact HR|exact (original_model _ _ MO)|exact (original_model _ _ MK)|exact SH].
 - assert (U:derives G (field (src P) Q n D u X)) by (get H). eapply and_right;exact U.
 - exact (source_scope_for mode G O P N Q m k C n D E A u X i B H LK).
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Lookup [Ext C A;i;B] 2 LK)|get H].
Defined.
Definition zero_case_for mode G O P N Q m k C n D E A u X i B (H:derives G (inputs_for mode O P N Q m k C n D E A u X))
 (LK:derives G (lookup O (Ext C A) i B)) (IZ:derives G (Eq i Zero)) (SH:derives G (shift O A B)):derives G (output O (src P) Q m k C n D E A u i B).
Proof.
 pose (K:=src P). pose proof (worker_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as MK.
 assert (BU:derives G (Le u m)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G GExtend E u)|get H]).
 eapply (ArithmeticJointEnvironment.witness_intro _ O K Q m Zero _ _ _ _ _ i B u X);[exact BU|get H| | | |].
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticHereditaryConstructors.get_zero G (worker_bound K) (syntax_table K) (Succ (syntax_bound K)) (worker_table K) E u);
 [exact (worker_model _ _ MK)|eapply get_room;[get H|get H|apply zero|exact BU]]].
   split;[apply eq_reflexivity|split;[apply symmetry;exact IZ|split;[apply eq_reflexivity|exact tt]]].
 - eapply (shifted_for mode _ O P N Q m k C n D E A u X i B A X);[exact H|exact LK|exact SH|get H].
 - assert (U:derives G (field K Q n D u X)) by (get H);eapply and_left;exact U.
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (no_head_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)|apply here].
Defined.
Definition successor_value_for mode G O P N Q m k C n D E A u X i B j T x V (H:derives G (inputs_for mode O P N Q m k C n D E A u X))
 (BI:derives G (Le (Succ j) k)) (II:derives G (Eq i (Succ j))) (LK:derives G (lookup O (Ext C A) i B))
 (SH:derives G (shift O T B)) (BX:derives G (Le x m)) (BV:derives G (Le V m))
 (J:derives G (ArithmeticJointEnvironment.value O (src P) Q Zero k C n D E j T x V)):derives G (output O (src P) Q m k C n D E A u i B).
Proof.
 pose (K:=src P). pose proof (worker_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as MK.
 eapply (ArithmeticJointEnvironment.witness_intro _ O K Q m Zero _ _ _ _ _ i B x V);[exact BX|exact BV| | |get J|].
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticHereditaryConstructors.get_successor G (worker_bound K) (syntax_table K) (Succ (syntax_bound K)) (worker_table K) E u j x);
 [exact (worker_model _ _ MK)|get J|eapply get_room;[get H|get H| |exact BX]]].
   + split;[apply eq_reflexivity|split;[apply symmetry;exact II|split;[apply eq_reflexivity|exact tt]]].
   + eapply transitive;[exact BI|apply ArithmeticCallBounds.forget_successor;get H].
 - eapply (shifted_for mode _ O P N Q m k C n D E A u X i B T V);[exact H|exact LK|exact SH|get J].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;eapply (ArithmeticFusedSpineImages.use _ K k E j x);[get H|exact BI|get J]|apply here].
Defined.
Lemma shift_ren O t s g:rename_formula g (shift O t s)=shift (rename_parameters g O) (rename_term g t) (rename_term g s).
Proof. unfold shift;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition successor_case_for mode G O P N Q m k C n D E A u X i B j T (H:derives G (inputs_for mode O P N Q m k C n D E A u X))
 (BI:derives G (Le (Succ j) k)) (II:derives G (Eq i (Succ j))) (LK:derives G (lookup O (Ext C A) i B))
 (OLD:derives G (lookup O C j T)) (SH:derives G (shift O T B)):derives G (output O (src P) Q m k C n D E A u i B).
Proof.
 pose proof (push 2 m G _ H) as PH;unfold raise in PH;rewrite (inputs_ren_for mode) in PH.
 pose proof (push 2 m G _ BI) as PB;pose proof (push 2 m G _ II) as PI.
 pose proof (push 2 m G _ LK) as PL;unfold raise in PL;rewrite lookup_rename,ArithmeticBinaryConstructors.binary_rename in PL.
 pose proof (push 2 m G _ SH) as PS;unfold raise in PS;rewrite shift_ren in PS.
 eapply (eliminate 2 m);[|eapply (ArithmeticJointEnvironment.use _ O (src P) Q m Zero k C n D E j T);[get H|exact BI|exact OLD]].
 unfold raise;rewrite output_ren.
 eapply (successor_value_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q) (up 2 m) (up 2 k)
 (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 X) (up 2 i) (up 2 B) (up 2 j) (up 2 T) (Var 1) (Var 0));
 [apply under;exact PH|apply under;exact PB|apply under;exact PI|apply under;exact PL|apply under;exact PS|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 m G 1 ltac:(lia))|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 m G 0 ltac:(lia))|apply here].
Defined.
Definition entry_for mode G O P N Q m k C n D E A u X i B (H:derives G (inputs_for mode O P N Q m k C n D E A u X))
 (BI:derives G (Le (Succ i) (Succ k))) (LK:derives G (lookup O (Ext C A) i B)):derives G (output O (src P) Q m k C n D E A u i B).
Proof.
 pose (W:=syntax_bound O).
 pose proof (push 2 W G _ H) as PH;unfold raise in PH;rewrite (inputs_ren_for mode) in PH.
 pose proof (push 2 W G _ BI) as PB.
 pose proof (push 2 W G _ LK) as PL;unfold raise in PL;rewrite lookup_rename,ArithmeticBinaryConstructors.binary_rename in PL.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G (syntax_bound O) (syntax_table O) C A i B (original_model _ O ltac:(get H)) LK)| |].
 - eapply (zero_case_for mode _ O P N Q m k C n D E A u X);[apply under;exact H|apply under;exact LK|eapply and_left;apply here|eapply and_right;apply here].
 - eapply (eliminate 2 W);[|apply here];unfold raise;rewrite output_ren.
   match goal with |-derives (?V::?Z) _=>assert (weakened:forall F,derives (ArithmeticBoundedQuantifierBlocks.context 2 W G) F->derives (V::Z) F) by
   (intros F FF;apply under;refine (weaken _ _ _ _ FF);apply context_inclusion;intros q Hq;right;exact Hq) end.
   eapply (successor_case_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q) (up 2 m) (up 2 k)
   (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 X) (up 2 i) (up 2 B) (Var 0) (Var 1));
   [exact (weakened _ PH)| |eapply and_left;apply here|exact (weakened _ PL)|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
   apply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply successor;eapply and_left;apply here|exact (weakened _ PB)].
Defined.
Definition extended O K Q m k C n D E A u:=And (ArithmeticJointEnvironment.environment O K Q m Zero (Succ k) (Ext C A) n D (Ext E u))
 (ArithmeticFusedSpineImages.images K (Succ k) (Ext E u)).
Definition append_for mode G O P N Q m k C n D E A u X (H:derives G (inputs_for mode O P N Q m k C n D E A u X)):
 derives G (extended O (src P) Q m k C n D E A u).
Proof.
 pose (K:=src P);pose proof (worker_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as MK.
 assert (U:derives G (field K Q n D u X)) by (get H).
 assert (F:derives G (ArithmeticFusedSpineExtension.support P N m)) by (get H).
 pose proof (ArithmeticFusedSpineExtension.extend G K n k E u MK (base_state_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) ltac:(get H) (and_right _ _ _ U)
 ltac:(eapply transitive;[eapply (ArithmeticUniformRawReplacement.environment_bound G m);get H|get F])) as S.
 apply and_intro;[apply and_intro;[get S|apply and_intro;[get S|]]|].
 - pose proof (push 2 (syntax_bound O) G _ H) as PH;unfold raise in PH;rewrite (inputs_ren_for mode) in PH.
   apply introduce,imp_intro,imp_intro;eapply (entry_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 P)
   (up_parameters 2 N) (up_parameters 2 Q) (up 2 m) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 X) (Var 1) (Var 0));
   [apply under,under;exact PH|apply under,here|apply here].
 - eapply ArithmeticFusedSpineImages.append;[exact MK|get H|exact (no_head_for mode _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)].
Defined.
(** The source supplies the sibling's typing only in Q. Its bare normality
    and scope in K follow from its visible code and a fixed numerical bound. *)
Definition sibling G K Q m n D u X (MK:derives G (conditions K)) (MQ:derives G (conditions Q))
 (S:derives G (Le (ArithmeticPolynomialWorkerScope.capacity m) (syntax_bound K)))
 (R:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (invoke Scope [m;m])) (normal_bound K)))
 (BN:derives G (Le n m)) (BU:derives G (Le u m))
 (V:derives G (ArithmeticFusedCompactVariableOrigin.typed Q n D u X)):derives G (And (scope K n u) (field K Q n D u X)).
Proof.
 assert (SC:derives G (scope K n u)) by (eapply (ArithmeticPolynomialWorkerScope.from_normal _ Q m);
 [exact MQ|exact (original_model _ _ MK)|exact S|exact BN|exact BU|get V]).
 apply and_intro;[exact SC|apply and_intro;[get V|]].
 eapply (ArithmeticRawNormalRecovery.recover _ true);[exact (normal_model _ _ MQ)|exact (original_model _ _ MK)|exact (normal_model _ _ MK)|exact R|get V|exact SC|].
 unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.

(** Preserve the original source-context API. The scoped instance needs only
    actual lookup scopes, which can be recovered from original typing. *)
Definition inputs_ren:=inputs_ren_for false.
Definition inputs:=inputs_for false.
Definition worker:=worker_for false.
Definition base_state:=base_state_for false.
Definition no_head:=no_head_for false.
Definition shifted:=shifted_for false.
Definition zero_case:=zero_case_for false.
Definition successor_value:=successor_value_for false.
Definition successor_case:=successor_case_for false.
Definition entry:=entry_for false.
Definition append:=append_for false.
End ArithmeticFusedMixedTelescope.
Print Assumptions ArithmeticFusedMixedTelescope.append.
Print Assumptions ArithmeticFusedMixedTelescope.sibling.
Print Assumptions ArithmeticFusedMixedTelescope.append_for.

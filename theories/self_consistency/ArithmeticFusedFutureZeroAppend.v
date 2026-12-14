(** Extend the entire initial supported zero-rank environment with a
    computed argument. Old images retain their exact target-side support;
    source lookup and replacement move across the new declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLookupViews ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticPrefixTypingSupport ArithmeticSupportedEnvironmentSyntax ArithmeticFusedSpineImages ArithmeticFusedMixedTelescope ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage.
Module ArithmeticFusedFutureZeroAppend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation typeup:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation typeren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation input:=ArithmeticFusedMixedTelescope.inputs_for.
Local Abbreviation shift:=ArithmeticFusedMixedTelescope.shift.
Local Abbreviation support:=ArithmeticPrefixTypingSupport.support.
Local Abbreviation old O S Q K m k C n D E:=(ArithmeticSupportedEnvironmentSyntax.entries O S Q K m Zero k C n D Zero k C n D E).
Local Abbreviation joined S Q K m k C n D E i B:=(ArithmeticSupportedEnvironmentSyntax.witness S Q K m Zero k C n D Zero n D E i B).
Local Abbreviation value S Q K m k C n D E j A u V:=(ArithmeticSupportedEnvironmentSyntax.value S Q K m Zero k C n D Zero n D E j A u V).
Local Abbreviation out S Q K m k C n D E A u i B:=(joined S Q K m (Succ k) (ext C A) n D (ext E u) i B).
Local Abbreviation target O S Q K m k C n D E A u:=(ArithmeticSupportedEnvironmentSyntax.environment O S Q K m Zero (Succ k) (ext C A) n D Zero (Succ k) (ext C A) n D (ext E u)).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition ready_for mode O W N J S0 Q m k C n D E A u V:=And (input mode O W N J m k C n D E A u V) (And (old O S0 Q (src W) m k C n D E) (support Q m n D Zero n D u V)).
Lemma ready_ren_for mode O W N J S0 Q m k C n D E A u V g:rename_formula g (ready_for mode O W N J S0 Q m k C n D E A u V)=ready_for mode (rename_parameters g O) (ArithmeticWorkerConstructionSetup.rename_parameters g W)
 (rename_parameters g N) (rename_parameters g J) (typeren g S0) (typeren g Q) (rename_term g m) (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g D) (rename_term g E) (rename_term g A) (rename_term g u) (rename_term g V).
Proof. unfold ready_for;cbn [rename_formula];rewrite (ArithmeticFusedMixedTelescope.inputs_ren_for mode),ArithmeticSupportedEnvironmentSyntax.entries_rename,ArithmeticPrefixTypingSupport.support_rename;reflexivity. Qed.
Lemma out_ren S Q K m k C n D E A u i B g:rename_formula g (out S Q K m k C n D E A u i B)=out (typeren g S) (typeren g Q) (rename_parameters g K) (rename_term g m) (rename_term g k) (rename_term g C)
 (rename_term g n) (rename_term g D) (rename_term g E) (rename_term g A) (rename_term g u) (rename_term g i) (rename_term g B).
Proof. rewrite ArithmeticSupportedEnvironmentSyntax.witness_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition newest_for mode G O W N J S0 S Q m k C n D E A u V i B (H:derives G (ready_for mode O W N J S0 Q m k C n D E A u V))
 (I:derives G (Eq i Zero)) (L:derives G (lookup O (ext C A) i B)) (SH:derives G (shift O A B)):derives G (out S Q (src W) m k C n D E A u i B).
Proof. pose proof (and_left _ _ _ H) as M;pose proof (ArithmeticFusedMixedTelescope.worker_for mode _ O W N J m k C n D E A u V M) as MK.
 assert (BU:derives G (Le u m)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G GExtend E u)|getH M]).
 eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro _ S Q (src W) m Zero (Succ k) (ext C A) n D Zero n D (ext E u) i B u V);[exact BU|getH M|].
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticHereditaryConstructors.get_zero G (worker_bound (src W)) (syntax_table (src W)) (Succ (syntax_bound (src W))) (worker_table (src W)) E u);
 [exact (worker_model _ _ MK)|eapply ArithmeticFusedMixedTelescope.get_room;[getH M|getH M|apply zero|exact BU]]].
 split;[apply eq_reflexivity|split;[apply symmetry;exact I|split;[apply eq_reflexivity|exact tt]]].
 - apply and_intro.
   + eapply (ArithmeticFusedMixedTelescope.shifted_for mode _ O W N J m k C n D E A u V i B A V);[exact M|exact L|exact SH|getH M].
   + apply and_intro;[getH H|apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (ArithmeticFusedMixedTelescope.no_head_for mode _ O W N J m k C n D E A u V M)|apply here]].
Defined.
Definition older_for mode G O W N J S0 S Q m k C n D E A u V i B j T x Y (H:derives G (ready_for mode O W N J S0 Q m k C n D E A u V))
 (BI:derives G (Le (Succ j) k)) (I:derives G (Eq i (Succ j))) (L:derives G (lookup O (ext C A) i B)) (SH:derives G (shift O T B))
 (BX:derives G (Le x m)) (BY:derives G (Le Y m)) (F:derives G (value S0 Q (src W) m k C n D E j T x Y)):
 derives G (out S Q (src W) m k C n D E A u i B).
Proof. pose proof (and_left _ _ _ H) as M;pose proof (ArithmeticFusedMixedTelescope.worker_for mode _ O W N J m k C n D E A u V M) as MK.
 eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro _ S Q (src W) m Zero (Succ k) (ext C A) n D Zero n D (ext E u) i B x Y);[exact BX|exact BY|].
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticHereditaryConstructors.get_successor G (worker_bound (src W)) (syntax_table (src W)) (Succ (syntax_bound (src W))) (worker_table (src W)) E u j x);
 [exact (worker_model _ _ MK)|getH F|eapply ArithmeticFusedMixedTelescope.get_room;[getH M|getH M| |exact BX]]].
   + split;[apply eq_reflexivity|split;[apply symmetry;exact I|split;[apply eq_reflexivity|exact tt]]].
   + eapply transitive;[exact BI|apply ArithmeticCallBounds.forget_successor;getH M].
 - apply and_intro.
   + eapply (ArithmeticFusedMixedTelescope.shifted_for mode _ O W N J m k C n D E A u V i B T Y);[exact M|exact L|exact SH|getH F].
   + apply and_intro;[getH F|apply imp_intro,false_elim;eapply imp_elim;[apply under;eapply (ArithmeticFusedSpineImages.use _ (src W) k E j x);[getH M|exact BI|getH F]|apply here]].
Defined.
Definition lookup_old_for mode G O W N J S0 S Q m k C n D E A u V i B j T (H:derives G (ready_for mode O W N J S0 Q m k C n D E A u V))
 (BI:derives G (Le (Succ j) k)) (I:derives G (Eq i (Succ j))) (L:derives G (lookup O (ext C A) i B)) (OLD:derives G (lookup O C j T)) (SH:derives G (shift O T B)):
 derives G (out S Q (src W) m k C n D E A u i B).
Proof. pose proof (push 2 m G _ H) as PH;unfold raise in PH;rewrite (ready_ren_for mode) in PH.
 pose proof (push 2 m G _ BI) as PB;pose proof (push 2 m G _ I) as PI.
 pose proof (push 2 m G _ L) as PL;unfold raise in PL;rewrite lookup_rename,ArithmeticBinaryConstructors.binary_rename in PL.
 pose proof (push 2 m G _ SH) as PS;unfold raise in PS;rewrite ArithmeticFusedMixedTelescope.shift_ren in PS.
 eapply (eliminate 2 m);[|eapply (ArithmeticSupportedEnvironmentSyntax.use_entries _ O S0 Q (src W) m Zero k C n D Zero k C n D E j T);[getH H|exact BI|exact OLD]].
 unfold raise;rewrite out_ren. eapply (older_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 W) (up_parameters 2 N) (up_parameters 2 J) (typeup 2 S0) (typeup 2 S) (typeup 2 Q)
 (up 2 m) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 V) (up 2 i) (up 2 B) (up 2 j) (up 2 T) (Var 1) (Var 0));
 [apply under;exact PH|apply under;exact PB|apply under;exact PI|apply under;exact PL|apply under;exact PS|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 m G 1 ltac:(lia))|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 m G 0 ltac:(lia))|apply here].
Defined.
Definition entry_for mode G O W N J S0 S Q m k C n D E A u V i B (H:derives G (ready_for mode O W N J S0 Q m k C n D E A u V))
 (BI:derives G (Le (Succ i) (Succ k))) (L:derives G (lookup O (ext C A) i B)):derives G (out S Q (src W) m k C n D E A u i B).
Proof. pose (b:=syntax_bound O). pose proof (and_left _ _ _ H) as M.
 pose proof (push 2 b G _ H) as PH;unfold raise in PH;rewrite (ready_ren_for mode) in PH.
 pose proof (push 2 b G _ BI) as PB;pose proof (push 2 b G _ L) as PL;unfold raise in PL;rewrite lookup_rename,ArithmeticBinaryConstructors.binary_rename in PL.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G (syntax_bound O) (syntax_table O) C A i B (original_model _ O ltac:(getH M)) L)| |].
 - eapply (newest_for mode _ O W N J S0 S Q m k C n D E A u V);[apply under;exact H|eapply and_left;apply here|apply under;exact L|eapply and_right;apply here].
 - eapply (eliminate 2 b);[|apply here];unfold raise;rewrite out_ren.
   match goal with |-derives (?V0::?Z) _=>assert (weakened:forall F,derives (ArithmeticBoundedQuantifierBlocks.context 2 b G) F->derives (V0::Z) F) by
   (intros F FF;apply under;refine (weaken _ _ _ _ FF);apply context_inclusion;intros q Hq;right;exact Hq) end.
   eapply (lookup_old_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 W) (up_parameters 2 N) (up_parameters 2 J) (typeup 2 S0) (typeup 2 S) (typeup 2 Q)
   (up 2 m) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 V) (up 2 i) (up 2 B) (Var 0) (Var 1));
   [exact (weakened _ PH)| |eapply and_left;apply here|exact (weakened _ PL)|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
   apply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply successor;eapply and_left;apply here|exact (weakened _ PB)].
Defined.
Definition append_for mode G O W N J S0 S Q m k C n D E A u V (H:derives G (ready_for mode O W N J S0 Q m k C n D E A u V)):
 derives G (target O S Q (src W) m k C n D E A u).
Proof. pose proof (ArithmeticFusedMixedTelescope.append_for mode _ O W N J m k C n D E A u V (and_left _ _ _ H)) as M. pose proof (and_left _ _ _ M) as EA.
 unfold ArithmeticSupportedEnvironmentSyntax.environment;apply and_intro;[getH EA|apply and_intro;[getH EA|]].
 pose (b:=syntax_bound O). pose proof (push 2 b G _ H) as PH;unfold raise in PH;rewrite (ready_ren_for mode) in PH.
 apply introduce,imp_intro,imp_intro;eapply (entry_for mode _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 W) (up_parameters 2 N) (up_parameters 2 J)
 (typeup 2 S0) (typeup 2 S) (typeup 2 Q) (up 2 m) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 A) (up 2 u) (up 2 V) (Var 1) (Var 0));
 [apply under,under;exact PH|apply under,here|apply here].
Defined.

(** Original context-based entry points remain the false instance. *)
Definition ready_ren:=ready_ren_for false.
Definition ready:=ready_for false.
Definition newest:=newest_for false.
Definition older:=older_for false.
Definition lookup_old:=lookup_old_for false.
Definition entry:=entry_for false.
Definition append:=append_for false.
Definition computed G P O W N S0 S m k C E A t T u V (M:derives G (ArithmeticFusedFutureWorldEnvironment.initial P)) (H:derives G (ArithmeticFusedFutureComputedEntry.joined P t T u V))
 (Y:derives G (ArithmeticFusedFutureZeroImage.prior O W N (ArithmeticFusedFutureWorldEnvironment.target P) m k C (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) E A u V))
 (C0:derives G (ArithmeticFusedFutureZeroImage.crossing P W)) (J0:derives G (ArithmeticFusedFutureZeroImage.shared (ArithmeticFusedFutureWorldEnvironment.prefixes P) (ArithmeticFusedFutureWorldEnvironment.target P)))
 (CL:derives G (classified (ArithmeticFusedFutureWorldEnvironment.target P) Zero (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) V))
 (OLD:derives G (old O S0 (ArithmeticFusedFutureWorldEnvironment.prefixes P) (src W) m k C (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) E)):
 derives G (target O S (ArithmeticFusedFutureWorldEnvironment.prefixes P) (src W) m k C (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) E A u).
Proof. eapply (append _ O W N (ArithmeticFusedFutureWorldEnvironment.target P) S0 S (ArithmeticFusedFutureWorldEnvironment.prefixes P) m k C (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) E A u V);apply and_intro.
 - exact (ArithmeticFusedFutureZeroImage.before _ P O W N m k C E A t T u V M H Y C0 CL).
 - apply and_intro;[exact OLD|exact (ArithmeticFusedFutureZeroImage.support _ P W m t T u V H C0 J0)].
Defined.
End ArithmeticFusedFutureZeroAppend.
Print Assumptions ArithmeticFusedFutureZeroAppend.append.
Print Assumptions ArithmeticFusedFutureZeroAppend.computed.
Print Assumptions ArithmeticFusedFutureZeroAppend.append_for.

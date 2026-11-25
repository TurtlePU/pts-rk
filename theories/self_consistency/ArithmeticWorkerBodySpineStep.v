(** A generated prefix carries a real replacement and normal result. Extending the literal prefix may perform another genuine beta. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryFunctionality
 ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticFusedIdentityLimit
 ArithmeticRawSingleSubstitution ArithmeticSubstitutionModelRecovery ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier
 ArithmeticNormalEnvironmentBounds ArithmeticTermTowerBounds ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticScopeCarrier ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticJointApplicationBounds ArithmeticFusedZeroReplaySyntax
 ArithmeticFusedZeroReplay ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticWorkerBodyAtomicSubstitution
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySiblingOrigin ArithmeticOriginalModelExistence
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodyAtomicApplication ArithmeticWorkerBodyFunctionalArgument ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds.

Module ArithmeticWorkerBodySpineStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.

Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Local Ltac select p:=ArithmeticWorkerBodyRankOneResult.select_from p.
Local Ltac pair_bounds:=first [assumption|apply reflexive|apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[pair_bounds|pair_bounds]].

Import ArithmeticWorkerBodyFunctionalRoom.ArithmeticWorkerBodyFunctionalRoom ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.

Import ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition state N w r n E p:=BEx w (And
 (replaced (rename_parameters S N) (Succ (shift_term r)) (shift_term n) (shift_term E) (shift_term p) (Var 0))
 (seen true (rename_parameters S N) (shift_term n) (Var 0))).
Lemma state_rename N w r n E p g:rename_formula g (state N w r n E p)=
 state (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g p).
Proof. unfold state,BEx,seen,replaced;cbn [rename_formula rename_term];rewrite !rename_shift,!fact_rename;
 cbn [map rename_term lift_rename];unfold rename_parameters;cbn;rewrite !rename_shift;reflexivity. Qed.
Lemma state_subst N w r n E p g:subst_formula g (state N w r n E p)=
 state (subst_parameters g N) (subst_term g w) (subst_term g r) (subst_term g n) (subst_term g E) (subst_term g p).
Proof. unfold state,BEx,seen,replaced;cbn [subst_formula subst_term];rewrite !lift_shift,!fact_subst;
 cbn [map subst_term lift_subst];unfold subst_parameters,rename_parameters;cbn;rewrite !lift_shift;reflexivity. Qed.
Lemma state_bounded N w r n E p:bounded (state N w r n E p).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Definition put G N w r n E p x (B:derives G (Le x w)) (R:derives G (replaced N (Succ r) n E p x))
 (X:derives G (seen true N n x)):derives G (state N w r n E p).
Proof. apply (ex_intro _ _ x);unfold inst,replaced,seen;cbn [subst_formula subst_term replace_zero].
 rewrite !fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero rename_parameters map_parameters worker_table worker_bound normal_table normal_bound].
 fold shift_term;rewrite !instantiate_shift_term;apply and_intro;[exact B|apply and_intro;assumption]. Defined.
Definition edge N w r n E p h a:=And (conditions N) (And (Le (iterate 466 w) (worker_bound N)) (And (Le (Succ r) w)
 (And (Le n w) (And (Le p w) (And (Le h w) (And (Le a w) (And (Le E (large w)) (seen false N n a)))))))).
Lemma edge_rename N w r n E p h a g:rename_formula g (edge N w r n E p h a)=
 edge (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g E)
 (rename_term g p) (rename_term g h) (rename_term g a).
Proof. unfold edge,large,seen;cbn [rename_formula rename_term];rewrite conditions_rename,!iterate_rename,fact_rename;reflexivity. Qed.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition assemble G N w r n E p h a f x (H:derives G (edge N w r n E p h a))
 (BF:derives G (Le f w)) (F:derives G (replaced N (Succ r) n E p f)) (A:derives G (replaced N (Succ r) n E h a))
 (BX:derives G (Le x (iterate 24 w))) (AP:derives G (ArithmeticWorkerBodyAtomicApplication.app N r n f a x))
 (NX:derives G (seen true N n x)):derives G (state N (iterate 24 w) r n E (binary TApp p h)).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (room:derives G (Le (iterate 466 w) (worker_bound N))) by (select H).
 assert (pL:derives G (Le (binary TApp p h) (large w))) by (eapply transitive;[apply ArithmeticWorkerBodyPairPrice.application;select H|apply height_monotone;lia]).
 assert (EL:derives G (Le E (large w))) by (select H).
 assert (XL:derives G (Le x (large w))) by (eapply transitive;[exact BX|apply height_monotone;lia]).
 assert (rL:derives G (Le (Succ r) (large w))) by (apply current;select H).
 assert (nL:derives G (Le n (large w))) by (apply current;select H).
 eapply put;[exact BX| |exact NX].
 eapply ArithmeticHereditaryConstructors.replace_application;[exact (worker_model _ _ M)|exact F|exact A|exact AP|fit G N w room].
Defined.
Definition with_head G N w r n E p h a f (H:derives G (edge N w r n E p h a))
 (BF:derives G (Le f w)) (NF:derives G (seen true N n f)) (F:derives G (replaced N (Succ r) n E p f))
 (A:derives G (replaced N (Succ r) n E h a)):derives G (state N (iterate 24 w) r n E (binary TApp p h)).
Proof.
 assert (start:derives G (ArithmeticWorkerBodyAtomicApplication.start N w r n f a)).
 { unfold ArithmeticWorkerBodyAtomicApplication.start;apply and_intro;[select H|apply and_intro;[select H|]].
   apply and_intro;[apply ArithmeticCallBounds.forget_successor;select H|].
   repeat first [assumption|select H|apply and_intro]. }
 pose proof (ArithmeticWorkerBodyAtomicApplication.construct G N w r n f a start) as EX.
 pose proof (renaming _ _ S H) as PH;rewrite edge_rename in PH.
 pose proof (renaming _ _ S BF) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ S F) as PF;rewrite replaced_rename in PF.
 pose proof (renaming _ _ S A) as PA;rewrite replaced_rename in PA.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite state_rename,iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (assemble _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term E) (shift_term p) (shift_term h) (shift_term a)
 (shift_term f) (Var 0));[relax PH|relax PB|relax PF|relax PA| | |].
 - match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (here C F)) as X end.
   unfold shift_term;rewrite <-iterate_rename;exact X.
 - match goal with |-derives (?F::?C) _=>exact (and_left _ _ _ (and_right _ _ _ (here C F))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
Defined.
Definition step G N w r n E p h a (H:derives G (edge N w r n E p h a)) (prefix:derives G (state N w r n E p))
 (arg:derives G (replaced N (Succ r) n E h a)):derives G (state N (iterate 24 w) r n E (binary TApp p h)).
Proof.
 pose proof (renaming _ _ S H) as PH;rewrite edge_rename in PH.
 pose proof (renaming _ _ S arg) as PA;rewrite replaced_rename in PA.
 eapply ex_elim;[exact prefix|];unfold shift_formula;rewrite state_rename,iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (with_head _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term E) (shift_term p) (shift_term h) (shift_term a) (Var 0));
 [relax PH| | | |relax PA].
 - match goal with |-derives (?F::?C) _=>exact (and_left _ _ _ (here C F)) end.
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_left _ _ _ (and_right _ _ _ (here C F))) end.
Defined.
Definition weak_step G N w r n I U p h a (H:derives G (edge N w r n (binary GExtend I U) p h a))
 (D:derives G (ArithmeticWorkerBodyWeakField.data N w (Succ r) n h U a I))
 (prefix:derives G (state N w r n (binary GExtend I U) p)):
 derives G (state N (iterate 24 w) r n (binary GExtend I U) (binary TApp p h)).
Proof. exact (step _ _ _ _ _ _ _ _ _ H prefix (ArithmeticWorkerBodyWeakField.weak _ _ _ _ _ _ _ _ _ D)). Defined.

End ArithmeticWorkerBodySpineStep.
Print Assumptions ArithmeticWorkerBodySpineStep.weak_step.

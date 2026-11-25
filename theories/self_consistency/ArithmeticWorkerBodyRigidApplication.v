(** Real normal and atomic replacements compose at the original application. The inner rigid head protects a binder-dependent argument of the outer beta. *)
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
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodySpineStep ArithmeticWorkerBodyAtomicApplication ArithmeticWorkerBodyFunctionalArgument ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds.

Module ArithmeticWorkerBodyRigidApplication.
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

Definition term_packet mode N w r n E p:=BEx w (And (replaced (rename_parameters S N) (Succ (shift_term r))
 (shift_term n) (shift_term E) (shift_term p) (Var 0)) (seen mode (rename_parameters S N) (shift_term n) (Var 0))).
Lemma packet_rename mode N w r n E p g:rename_formula g (term_packet mode N w r n E p)=
 term_packet mode (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g p).
Proof. unfold term_packet,replaced,seen,BEx;cbn [rename_formula rename_term];rewrite !rename_shift,!fact_rename;
 cbn [map rename_term lift_rename];unfold rename_parameters;cbn;rewrite !rename_shift;reflexivity. Qed.
Definition operand mode N w r n E p v:=And (Le v w) (And (replaced N (Succ r) n E p v) (seen mode N n v)).
Lemma operand_rename mode N w r n E p v g:rename_formula g (operand mode N w r n E p v)=operand mode
 (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g p) (rename_term g v).
Proof. unfold operand,seen;cbn [rename_formula];rewrite replaced_rename,fact_rename;reflexivity. Qed.
Definition place G mode N w r n E p v (O:derives G (operand mode N w r n E p v)):derives G (term_packet mode N w r n E p).
Proof. apply (ex_intro _ _ v);unfold inst,replaced,seen;cbn [subst_formula subst_term replace_zero].
 rewrite !fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero rename_parameters map_parameters worker_table worker_bound normal_table normal_bound].
 fold shift_term;rewrite !instantiate_shift_term;exact O. Defined.
Definition enlarge G mode N w z r n E p (B:derives G (Le w z)) (P:derives G (term_packet mode N w r n E p)):
 derives G (term_packet mode N z r n E p).
Proof. pose proof (renaming _ _ S B) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact P|];unfold shift_formula;rewrite packet_rename.
 eapply (place _ mode _ _ _ _ _ _ (Var 0)).
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as V end.
 apply and_intro;[eapply transitive;[eapply and_left;exact V|apply under;exact PB]|eapply and_right;exact V]. Defined.
Definition space N w r n E p h:=And (conditions N) (And (Le (iterate 466 w) (worker_bound N))
 (And (Le (Succ r) w) (And (Le n w) (And (Le p w) (And (Le h w) (Le E (large w))))))).
Lemma space_rename N w r n E p h g:rename_formula g (space N w r n E p h)=
 space (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g p) (rename_term g h).
Proof. unfold space,large;cbn [rename_formula rename_term];rewrite conditions_rename,!iterate_rename;reflexivity. Qed.
Definition cost (mode:bool):=if mode then 24 else 23.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition values G mode N w r n E p h f u (H:derives G (space N w r n E p h))
 (F:derives G (operand mode N w r n E p f)) (U:derives G (operand (negb mode) N w r n E h u)):
 derives G (term_packet mode N (iterate (cost mode) w) r n E (binary TApp p h)).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (room:derives G (Le (iterate 466 w) (worker_bound N))) by (select H).
 destruct mode.
 - assert (A:derives G (ArithmeticWorkerBodySpineStep.edge N w r n E p h u)).
   { unfold ArithmeticWorkerBodySpineStep.edge;apply and_intro;[exact M|apply and_intro;[exact room|]].
     repeat first [select H|select U|apply and_intro]. }
   exact (ArithmeticWorkerBodySpineStep.with_head _ _ _ _ _ _ _ _ _ _ A ltac:(select F) ltac:(select F) ltac:(select F) ltac:(select U)).
 - pose (v:=binary TApp f u).
   assert (V:derives G (Le v (iterate 23 w))) by (apply ArithmeticWorkerBodyPairPrice.application;[select F|select U]).
   assert (pL:derives G (Le (binary TApp p h) (large w))) by (eapply transitive;[apply ArithmeticWorkerBodyPairPrice.application;select H|apply height_monotone;lia]).
   assert (fL:derives G (Le f (large w))) by (apply current;select F).
   assert (uL:derives G (Le u (large w))) by (apply current;select U).
   assert (rL:derives G (Le (Succ r) (large w))) by (apply current;select H).
   assert (nL:derives G (Le n (large w))) by (apply current;select H).
   assert (EL:derives G (Le E (large w))) by (select H).
   assert (VL:derives G (Le v (large w))) by (eapply transitive;[exact V|apply height_monotone;lia]).
   assert (cap:derives G (Le (large w) (worker_bound N))) by (eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room]).
   assert (app:derives G (ArithmeticFusedZeroHead.application N (Succ r) n f u)).
   { eapply ArithmeticFusedZeroHead.from_head;[exact M|select F|fit G N w room]. }
   eapply (place _ false _ _ _ _ _ _ v);apply and_intro;[exact V|apply and_intro].
   + eapply ArithmeticHereditaryConstructors.replace_application;[exact (worker_model _ _ M)|select F|select U|exact app|fit G N w room].
   + eapply (ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact (normal_model _ _ M)|select F|select U|].
     eapply transitive;[apply (ArithmeticNormalCallBounds.kind_bound _ false)|].
     apply ArithmeticWorkerBodyAtomicFields.head;[exact M| |eapply transitive;[exact VL|exact cap]].
     apply successor_right;eapply transitive;[exact nL|eapply transitive;[exact cap|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition with_left G mode N w r n E p h f (H:derives G (space N w r n E p h))
 (F:derives G (operand mode N w r n E p f)) (U:derives G (term_packet (negb mode) N w r n E h)):
 derives G (term_packet mode N (iterate (cost mode) w) r n E (binary TApp p h)).
Proof.
 pose proof (renaming _ _ S H) as PH;rewrite space_rename in PH.
 pose proof (renaming _ _ S F) as PF;rewrite operand_rename in PF.
 eapply ex_elim;[exact U|];unfold shift_formula;rewrite packet_rename,iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (values _ mode (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term E) (shift_term p)
 (shift_term h) (shift_term f) (Var 0));[relax PH|relax PF|apply here].
Defined.
Definition node G mode N w r n E p h (H:derives G (space N w r n E p h))
 (F:derives G (term_packet mode N w r n E p)) (U:derives G (term_packet (negb mode) N w r n E h)):
 derives G (term_packet mode N (iterate (cost mode) w) r n E (binary TApp p h)).
Proof.
 pose proof (renaming _ _ S H) as PH;rewrite space_rename in PH.
 pose proof (renaming _ _ S U) as PU;rewrite packet_rename in PU.
 eapply ex_elim;[exact F|];unfold shift_formula;rewrite packet_rename,iterate_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply (with_left _ mode (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term E)
 (shift_term p) (shift_term h) (Var 0));[relax PH|apply here|relax PU].
Defined.
Definition fusion G N w r n E p g h
 (room:derives G (Le (iterate 489 w) (worker_bound N))) (M:derives G (conditions N))
 (B:derives G (And (Le (Succ r) w) (And (Le n w) (And (Le E (large w)) (And (Le p w) (And (Le g w) (Le h w)))))))
 (P:derives G (term_packet true N w r n E p)) (G0:derives G (term_packet false N w r n E g))
 (H:derives G (term_packet true N w r n E h)):
 derives G (term_packet true N (iterate 47 w) r n E (binary TApp p (binary TApp g h))).
Proof.
 assert (first:derives G (space N w r n E g h)).
 { unfold space;apply and_intro;[exact M|apply and_intro;[|repeat first [select B|apply and_intro]]].
   eapply transitive with (t:=iterate 489 w);[apply height_monotone;lia|exact room]. }
 pose proof (node _ false _ _ _ _ _ _ _ first G0 H) as nested.
 assert (second:derives G (space N (iterate 23 w) r n E p (binary TApp g h))).
 { unfold space;apply and_intro;[exact M|apply and_intro;[rewrite <-iterate_add;exact room|]].
   do 3 (apply and_intro;[eapply transitive with (t:=w);[select B|apply increasing]|]).
   apply and_intro;[apply ArithmeticWorkerBodyPairPrice.application;select B|].
   eapply transitive with (t:=large w);[select B|apply monotone,increasing]. }
 change (derives G (term_packet true N (iterate (24+23) w) r n E (binary TApp p (binary TApp g h)))).
 rewrite iterate_add;eapply (node _ true _ _ _ _ _ _ _ second);[apply (enlarge _ true N w);[apply increasing|exact P]|exact nested].
Defined.

End ArithmeticWorkerBodyRigidApplication.
Print Assumptions ArithmeticWorkerBodyRigidApplication.node.
Print Assumptions ArithmeticWorkerBodyRigidApplication.fusion.

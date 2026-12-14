(** Uniform higher-rank application to an atomic argument, for any normal head. *)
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
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds.

Module ArithmeticWorkerBodyAtomicApplication.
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
Definition start N w r n f u:=And (conditions N) (And (Le (iterate 466 w) (worker_bound N)) (And (Le r w)
 (And (Le n w) (And (Le f w) (And (Le u w) (And (seen false N n u) (seen true N n f))))))).
Definition app N r n f u v:=ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply [Succ r;n;f;u;v].
Definition computed N w r n f u:=BEx (iterate 24 w) (And
 (app (rename_parameters S N) (shift_term r) (shift_term n) (shift_term f) (shift_term u) (Var 0))
 (seen true (rename_parameters S N) (shift_term n) (Var 0))).
Lemma start_rename N w r n f u g:rename_formula g (start N w r n f u)=
 start (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g f) (rename_term g u).
Proof. unfold start,seen;cbn [rename_formula];rewrite conditions_rename,iterate_rename,!fact_rename;reflexivity. Qed.
Lemma computed_rename N w r n f u g:rename_formula g (computed N w r n f u)=
 computed (rename_parameters g N) (rename_term g w) (rename_term g r) (rename_term g n) (rename_term g f) (rename_term g u).
Proof. unfold computed,BEx,app,seen;cbn [rename_formula rename_term];rewrite !rename_shift,iterate_rename,ArithmeticHereditaryFacts.fact_rename,fact_rename;
 cbn [map rename_term lift_rename];unfold rename_parameters;cbn;rewrite !rename_shift;reflexivity. Qed.
Definition present G N w r n f u v (V:derives G (Le v (iterate 24 w)))
 (A:derives G (app N r n f u v)) (normal:derives G (seen true N n v)):derives G (computed N w r n f u).
Proof. apply (ex_intro _ _ v);unfold inst,app,seen,ArithmeticHereditaryFacts.fact;cbn [subst_formula subst_term replace_zero].
 rewrite !fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero rename_parameters map_parameters worker_table worker_bound normal_table normal_bound].
 fold shift_term;rewrite !instantiate_shift_term;apply and_intro;[exact V|apply and_intro;assumption]. Defined.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition head_room G w r (R:derives G (Le r w)):derives G (Le (Succ r) (large w)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact R|].
 eapply transitive;[apply ArithmeticExponentLaws.lower|]. change (derives G (Le (iterate 1 w) (iterate 59 w)));apply height_monotone;lia. Defined.
Definition neutral G N w r n f u (H:derives G (start N w r n f u)) (atom:derives G (seen false N n f)):
 derives G (computed N w r n f u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (room:derives G (Le (iterate 466 w) (worker_bound N))) by (select H).
 pose proof (ArithmeticWorkerBodyPairPrice.application G f u w ltac:(select H) ltac:(select H)) as pair.
 assert (rL:derives G (Le (Succ r) (large w))) by (apply head_room;select H).
 assert (nL:derives G (Le n (large w))) by (apply current;select H).
 assert (fL:derives G (Le f (large w))) by (apply current;select H).
 assert (uL:derives G (Le u (large w))) by (apply current;select H).
 assert (pL:derives G (Le (binary TApp f u) (large w))) by (eapply transitive;[exact pair|apply height_monotone;lia]).
 assert (L:derives G (Le (large w) (worker_bound N))) by (eapply transitive with (t:=iterate 466 w);[apply height_monotone;lia|exact room]).
 eapply (present _ N w r n f u (binary TApp f u));[eapply transitive;[exact pair|apply height_monotone;lia]| |].
 - eapply ArithmeticFusedZeroHead.from_head;[exact M|exact atom|fit G N w room].
 - eapply (ArithmeticWorkerBodyAtomicFields.promote _ true N);[exact M|].
   eapply (ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact (normal_model _ _ M)|exact atom| |].
   + eapply (ArithmeticWorkerBodyAtomicFields.promote _ true N);[exact M|select H].
   + eapply transitive;[apply (ArithmeticNormalCallBounds.kind_bound _ false)|].
     apply ArithmeticWorkerBodyAtomicFields.head;[exact M| |eapply transitive;[exact pL|exact L]].
     apply successor_right;eapply transitive;[exact nL|eapply transitive;[exact L|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition lambda_value G N w r n f u Ann t x (H:derives G (start N w r n f u)) (E:derives G (Eq (binary TLam Ann t) f))
 (BX:derives G (Le x (ArithmeticWorkerBodyRankOneResult.code w))) (FX:derives G (observed N r n t u x)) (NX:derives G (seen true N n x)):
 derives G (computed N w r n f u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (room:derives G (Le (iterate 466 w) (worker_bound N))) by (select H).
 assert (rL:derives G (Le (Succ r) (large w))) by (apply head_room;select H).
 assert (nL:derives G (Le n (large w))) by (apply current;select H).
 assert (fL:derives G (Le (binary TLam Ann t) (large w))) by (eapply left_equality;[apply symmetry;exact E|apply current;select H]).
 assert (uL:derives G (Le u (large w))) by (apply current;select H).
 assert (xL:derives G (Le x (large w))) by (apply output;exact BX).
 eapply (present _ N w r n f u x);[| |exact NX].
 - eapply transitive;[exact BX|];rewrite <-ArithmeticWorkerBodyRankOneOrigin.price_height;apply ArithmeticWorkerBodyRankOneResult.tower_bound.
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticHereditaryConstructors.apply_beta G _ _ _ _ r n Ann t u x);[exact (worker_model _ _ M)|exact FX|fit G N w room]].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Definition lambda G N w r n f u Ann t (H:derives G (start N w r n f u)) (E:derives G (Eq (binary TLam Ann t) f))
 (NT:derives G (seen true N (Succ n) t)):derives G (computed N w r n f u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (R:derives G (reserve N w)) by (apply ArithmeticWorkerBodyAtomicPrice.price;select H).
 assert (TW:derives G (Le t w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G TLam Ann t)|eapply left_equality;[apply symmetry;exact E|select H]]).
 assert (S0:derives G (source N w r n t u)) by (unfold source;repeat first [assumption|select H|apply and_intro]).
 pose proof (total _ _ _ _ _ _ _ S0) as EX.
 pose proof (renaming _ _ S H) as PH;rewrite start_rename in PH.
 pose proof (renaming _ _ S E) as PE;cbn [rename_formula] in PE;rewrite ArithmeticBinaryConstructors.binary_rename in PE.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite computed_rename.
 eapply (lambda_value _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term f) (shift_term u)
  (shift_term Ann) (shift_term t) (Var 0));[relax PH|relax PE| | |].
 - match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (here C F)) as B end.
   unfold shift_term;rewrite <-ArithmeticWorkerBodyRankOneResult.code_rename;exact B.
 - match goal with |-derives (?F::?C) _=>exact (and_left _ _ _ (and_right _ _ _ (here C F))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
Defined.

Import ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition construct G N w r n f u (H:derives G (start N w r n f u)):derives G (computed N w r n f u).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 eapply (ArithmeticNormalizedFacts.cases _ ArithmeticNormalizedProgram.Normal (normal_bound N) (syntax_table N) (Succ (syntax_bound N))
 (normal_table N) (Succ (normal_bound N)) [n;f]);[|exact (normal_model _ _ M)|select H].
 split;[|split;[|exact tt]].
 - pose proof (push 2 (normal_bound N) G _ H) as PH;unfold raise in PH;rewrite start_rename in PH.
   unfold branch,raise;rewrite computed_rename.
   match goal with |-derives (?K::?Ctx) _=>
    pose proof (argument _ ArithmeticNormalizedProgram.normal_atomic _ _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)
      [Var 0;Var 1] [n;f] 0 eq_refl (here Ctx K)) as EN;
    pose proof (argument _ ArithmeticNormalizedProgram.normal_atomic _ _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)
      [Var 0;Var 1] [n;f] 1 eq_refl (here Ctx K)) as EF;
    pose proof (recursive_premise _ ArithmeticNormalizedProgram.normal_atomic _ _ _ _ _
      0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.AtomicNormal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here Ctx K)) as A end.
   eapply neutral;[relax PH|]. eapply ArithmeticFactTransport.transport;[|exact A].
   split;[exact EN|split;[exact EF|exact tt]].
 - pose proof (push 3 (normal_bound N) G _ H) as PH;unfold raise in PH;rewrite start_rename in PH.
   unfold branch,raise;rewrite computed_rename.
   match goal with |-derives (?K::?Ctx) _=>
    pose proof (argument _ ArithmeticNormalizedProgram.normal_lambda _ _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)
      [Var 0;binary TLam (Var 1) (Var 2)] [n;f] 0 eq_refl (here Ctx K)) as EN;
    pose proof (argument _ ArithmeticNormalizedProgram.normal_lambda _ _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)
      [Var 0;binary TLam (Var 1) (Var 2)] [n;f] 1 eq_refl (here Ctx K)) as EF;
    pose proof (recursive_premise _ ArithmeticNormalizedProgram.normal_lambda _ _ _ _ _
      1 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ (Var 0);Var 2] ltac:(cbn;lia) eq_refl (here Ctx K)) as A end.
   eapply (lambda _ _ _ _ _ _ _ (Var 1) (Var 2));[relax PH|exact EF|].
   eapply ArithmeticFactTransport.transport;[|exact A]. split;[apply successor;exact EN|split;[apply eq_reflexivity|exact tt]].
Defined.

End ArithmeticWorkerBodyAtomicApplication.
Print Assumptions ArithmeticWorkerBodyAtomicApplication.construct.

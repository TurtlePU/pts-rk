(** A flat rank-one spine appends non-lambda zero-degree arguments. Even at
    a much larger worker observer, a lambda returned by its zero-grade
    replacement comes from a literal lambda in the retained original term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticFactTransport ArithmeticRawReplacementProgram ArithmeticSharedEnvironmentAgreement ArithmeticWorkerBodyZeroProjection
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticTypedEnvironment ArithmeticTypedShiftLambda
 ArithmeticEnvironmentScopeLookup ArithmeticWorkerBodyParallelHead ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedSpineImages.
Module ArithmeticFusedSpineHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation raw_model:=ArithmeticWorkerBodyParallelHead.raw_model.
Local Abbreviation raw:=ArithmeticWorkerBodyParallelHead.replacement.
Local Abbreviation images:=ArithmeticFusedSpineImages.images.
Local Abbreviation dims:=ArithmeticFusedRankOneEnvironmentReplay.inputs.
Local Abbreviation cost:=ArithmeticFusedRankOneEnvironmentReplay.cost.
Local Abbreviation models:=ArithmeticFusedRankOneEnvironmentReplay.models.
Local Abbreviation seed:=ArithmeticFusedRankOneEnvironmentReplay.seed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition room S K m:=And (conditions S) (And (conditions K) (And (Le (syntax_bound K) (syntax_bound S))
 (And (Le (worker_bound K) (worker_bound S)) (And (Le (cost m) (syntax_bound K)) (Le (cost m) (worker_bound K)))))).
Lemma room_ren S K m g:rename_formula g (room S K m)=room (rename_parameters g S) (rename_parameters g K) (rename_term g m).
Proof. unfold room;cbn [rename_formula];rewrite !conditions_rename,ArithmeticFusedRankOneEnvironmentReplay.cost_ren;reflexivity. Qed.
Definition larger_images G S K m seed_table n k E (M:derives G (models S K m seed_table)) (I:derives G (dims S m n k E))
 (H:derives G (images K k E)):derives G (images S k E).
Proof.
 pose (W:=worker_bound S).
 pose proof (push 2 W G _ M) as PM;unfold raise in PM;rewrite ArithmeticFusedRankOneEnvironmentReplay.models_ren in PM.
 pose proof (push 2 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticFusedRankOneEnvironmentReplay.inputs_ren in PI.
 pose proof (push 2 W G _ H) as PH;unfold raise in PH;rewrite ArithmeticFusedSpineImages.images_ren in PH.
 apply introduce,imp_intro,imp_intro;eapply (ArithmeticFusedSpineImages.use _ (up_parameters 2 K) (up 2 k) (up 2 E) (Var 1) (Var 0));[relax PH|apply under,here|].
 eapply (ArithmeticFusedRankOneEnvironmentReplay.lookup _ (up_parameters 2 S) (up_parameters 2 K) (up 2 m) (up 2 seed_table) (up 2 n) (up 2 k));
 [relax PM|relax PI|apply under,here|apply here].
Defined.
Definition transfer G S K m n k E (R:derives G (room S K m)) (I:derives G (dims S m n k E)) (H:derives G (images K k E)):
 derives G (images S k E).
Proof.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite room_ren in PR.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite ArithmeticFusedRankOneEnvironmentReplay.inputs_ren in PI.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite ArithmeticFusedSpineImages.images_ren in PH.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (seed m) (syntax_table K) (Succ (syntax_bound K)) (Succ (seed m)))|].
 unfold shift_formula;rewrite ArithmeticFusedSpineImages.images_ren.
 eapply (larger_images _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S K) (shift_term m) (Var 0) (shift_term n) (shift_term k) (shift_term E));
 [|apply under;exact PI|apply under;exact PH].
 unfold models;do 6 (apply and_intro;[apply under;get PR|]).
 eapply and_right;apply here.
Defined.
Definition from_raw G S T k n E t a b (M:derives G (conditions S)) (MT:derives G (raw_model S T))
 (SE:derives G (scoped S n k E)) (H:derives G (images S k E)) (RAW:derives G (raw S T n E t (Lam a b))):derives G (lambda t).
Proof.
 pose (W:=worker_bound S);pose (R:=syntax_table S);pose (d:=Succ (syntax_bound S)).
 pose (ys:=[n;E;t;Lam a b]).
 assert (cases:derives G (ArithmeticRelativeHornActions.program_at [ArithmeticRawReplacementProgram.variable_rule;ArithmeticRawReplacementProgram.binder_rule true]
 W R d T (Succ W) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace ys))).
 { eapply ArithmeticRelativeArgumentPruning.prune;[apply ArithmeticWorkerBodyParallelHead.output_plan|reflexivity|].
   eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticRawReplacementProgram.selection|].
   eapply ArithmeticRelativeHornCases.member_instance;[exact MT|eapply and_left;exact RAW|eapply and_right;exact RAW]. }
 eapply ArithmeticRelativeHornCases.run;[|exact cases];split;[|split;[|exact tt]].
 - pose proof (push 5 W G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 5 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticWorkerBodyParallelHead.raw_model_rename in PT.
   pose proof (push 5 W G _ SE) as PS;unfold raise in PS;rewrite scoped_rename in PS.
   pose proof (push 5 W G _ H) as PH;unfold raise in PH;rewrite ArithmeticFusedSpineImages.images_ren in PH.
   unfold ArithmeticRelativeHornCases.branch;apply false_elim.
   match goal with |-derives ?L _=>let rule:=constr:(ArithmeticRawReplacementProgram.variable_rule) in let op:=constr:(ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) in
   let arg:=constr:(ArithmeticRelativeHornArguments.argument L rule R d T (Succ W) op [Var 0;Var 1;unary TVar (Var 2);Var 4] ys) in
   pose proof (arg 1 eq_refl (here _ _)) as ee;pose proof (arg 3 eq_refl (here _ _)) as ev;
   pose proof (ArithmeticRelativeHornArguments.recursive_premise L rule R d T (Succ W) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace ys) 0
   (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as gv end.
   cbn [nth ys] in ev;unfold up in ev;rewrite ArithmeticBinaryConstructors.binary_rename in ev.
   match goal with |-derives ?L _=>pose proof (worker_model L (up_parameters 5 S) (under _ _ _ PM)) as mw;
   assert (val:derives L (ArithmeticFusedRankOneEnvironmentReplay.getf (up_parameters 5 S) (up 5 E) (Var 3) (Lam (up 5 a) (up 5 b)))) by
   (eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ false true);[apply under;exact PT|exact mw|eapply ArithmeticFactTransport.transport;[|exact gv];split;[exact ee|split;[apply eq_reflexivity|split;[exact ev|exact tt]]]]);
   pose proof (ArithmeticEnvironmentScopeLookup.lookup_scoped L _ _ _ _ (up 5 E) (up 5 n) (up 5 k) (Var 3) _ mw (under _ _ _ PS) val) as ix;
   eapply imp_elim;[exact (ArithmeticFusedSpineImages.use L (up_parameters 5 S) (up 5 k) (up 5 E) (Var 3) _ (under _ _ _ PH) (and_left _ _ _ ix) val)|apply ArithmeticTypedEnvironment.lambda_intro] end.
 - unfold ArithmeticRelativeHornCases.branch,raise;rewrite lambda_rename.
   eapply ArithmeticTypedShiftLambda.shape_equal;[|apply ArithmeticTypedEnvironment.lambda_intro].
   exact (ArithmeticRelativeHornArguments.argument _ (ArithmeticRawReplacementProgram.binder_rule true) R d T (Succ W) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
    [Var 0;Var 1;Lam (Var 2) (Var 3);Lam (Var 4) (Var 5)] ys 2 eq_refl (here _ _)).
Defined.
Definition at_worker G S k n E t a b (M:derives G (conditions S))
 (D:derives G (scoped S n k E)) (I:derives G (images S k E))
 (O:derives G (replaced S Zero n E t (Lam a b))):derives G (lambda t).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as MS;rewrite conditions_rename in MS.
 pose proof (renaming _ _ Datatypes.S D) as PS;rewrite scoped_rename in PS.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite ArithmeticFusedSpineImages.images_ren in PI.
 pose proof (renaming _ _ Datatypes.S O) as PO;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in PO.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound S) (syntax_table S) (Succ (syntax_bound S)) (Succ (worker_bound S)))|].
 unfold shift_formula;rewrite lambda_rename.
 eapply (from_raw _ (rename_parameters Datatypes.S S) (Var 0) (shift_term k) (shift_term n) (shift_term E) (shift_term t) (shift_term a) (shift_term b));
 [apply under;exact MS|eapply and_right;apply here|apply under;exact PS|apply under;exact PI|].
 eapply ArithmeticWorkerBodyZeroProjection.project;[exact (worker_model _ _ (under _ _ _ MS))|eapply and_right;apply here|apply under;exact PO].
Defined.
Definition headed G S k n E t u (M:derives G (conditions S))
 (D:derives G (scoped S n k E)) (I:derives G (images S k E))
 (O:derives G (replaced S Zero n E t u)) (L:derives G (lambda u)):
 derives G (lambda t).
Proof.
 pose proof (push 2 u G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 u G _ D) as PD;unfold raise in PD;rewrite scoped_rename in PD.
 pose proof (push 2 u G _ I) as PI;unfold raise in PI;rewrite ArithmeticFusedSpineImages.images_ren in PI.
 pose proof (push 2 u G _ O) as PO;unfold raise in PO;rewrite replaced_rename in PO.
 eapply (eliminate 2 u);[|exact L];unfold raise;rewrite lambda_rename.
 eapply (at_worker _ (up_parameters 2 S) (up 2 k) (up 2 n) (up 2 E) (up 2 t) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PD|apply under;exact PI|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PO].
 do 4 (split;[apply eq_reflexivity|]);split;[apply here|exact tt].
Defined.
Definition original G S K m k n E t a b (M:derives G (room S K m)) (D:derives G (dims S m n k E)) (I:derives G (images K k E))
 (O:derives G (replaced S Zero n E t (Lam a b))):derives G (lambda t).
Proof. exact (at_worker G S k n E t a b (and_left _ _ _ M) (and_left _ _ _ D) (transfer G S K m n k E M D I) O). Defined.
End ArithmeticFusedSpineHead.
Print Assumptions ArithmeticFusedSpineHead.original.
Print Assumptions ArithmeticFusedSpineHead.at_worker.
Print Assumptions ArithmeticFusedSpineHead.headed.

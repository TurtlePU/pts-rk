(** Move computed worker results to a larger readback checker. The result
    bound can also be enlarged, so preparing the ordinary substitutions
    and quotation tables does not constrain the worker's input carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticPrefixRules
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts
 ArithmeticHereditaryCarrier ArithmeticHereditaryProgram ArithmeticTypedSourceTransfer ArithmeticTypedSourceImages
 ArithmeticTypedSourceImageApplication ArithmeticTypedSourceProductTyping ArithmeticTypedSourceSortedWorker
 ArithmeticTypedSourcePairedWorker ArithmeticTypedSourceNeutralWorker.
Module ArithmeticTypedSourceWorkerTransfer.
Import ArithmeticEquality.ArithmeticEquality ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module T:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module C:=ArithmeticTypedSourceProductTyping.ArithmeticTypedSourceProductTyping.
Module X:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module P0:=ArithmeticTypedSourcePairedWorker.ArithmeticTypedSourcePairedWorker.
Module N0:=ArithmeticTypedSourceNeutralWorker.ArithmeticTypedSourceNeutralWorker.
Module S:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module J:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module W:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module F:=ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.

Definition extension P Q:=And (conditions P) (And (conditions Q) (And (Le (syntax_bound P) (syntax_bound Q))
 (And (Le (normal_bound P) (normal_bound Q)) (Le (worker_bound P) (worker_bound Q))))).
Lemma extension_rename P Q f:rename_formula f (extension P Q)=extension (rename_parameters f P) (rename_parameters f Q).
Proof. unfold extension;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Definition inclusion G P Q (H:derives G (extension P Q)):derives G (T.includes P Q).
Proof.
 apply and_intro;[apply T.joint;eapply and_left;exact H|apply and_intro;[apply T.joint;eapply and_left;eapply and_right;exact H|]].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact H|eapply and_left;do 3 eapply and_right;exact H].
Defined.
Definition worker G P Q op xs (E:derives G (extension P Q))
 (H:derives G (F.fact (worker_table P) (Succ (worker_bound P)) op xs)):
 derives G (F.fact (worker_table Q) (Succ (worker_bound Q)) op xs).
Proof.
 pose proof (and_left _ _ _ E) as MP;pose proof (and_left _ _ _ (and_right _ _ _ E)) as MQ.
 eapply ArithmeticHereditaryCarrier.two_model_fact;[do 4 eapply and_right;exact E|eapply and_left;do 2 eapply and_right;exact E|
 exact (original_model _ _ MP)|exact (original_model _ _ MQ)|exact (worker_model _ _ MP)|exact (worker_model _ _ MQ)|exact H].
Defined.
Definition components G P Q n D U V z a av b bv (E:derives G (T.includes P Q))
 (H:derives G (C.components P n D U V z a av b bv)):derives G (C.components Q n D U V z a av b bv).
Proof.
 do 2 (apply and_intro;[eapply (T.numeric G P Q Natural _ E);eapply and_left;exact H|apply and_right in H]).
 apply and_intro;[eapply (T.numeric G P Q Maximum _ E);eapply and_left;exact H|apply and_right in H].
 do 2 (apply and_intro;[eapply (T.auxiliary G P Q J.Normal _ E);eapply and_left;exact H|apply and_right in H]).
 apply and_intro;[eapply (T.auxiliary G P Q J.Typing _ E);eapply and_left;exact H|eapply (T.auxiliary G P Q J.Typing _ E);eapply and_right;exact H].
Defined.
Definition images G P Q n D f u A Cc F0 x df fi du ui z U V m w a av b bv (E:derives G (T.includes P Q))
 (H:derives G (X.values P n D f u A Cc F0 x df fi du ui z U V m w a av b bv)):
 derives G (X.values Q n D f u A Cc F0 x df fi du ui z U V m w a av b bv).
Proof.
 do 2 (apply and_intro;[eapply (T.auxiliary G P Q J.ReadN _ E);eapply and_left;exact H|apply and_right in H]).
 do 2 (apply and_intro;[eapply I.image_up;[exact E|eapply and_left;exact H]|apply and_right in H]).
 eapply components;[exact E|exact H].
Defined.
Definition sorted G P Q n D u g (E:derives G (T.includes P Q))
 (H:derives G (S.sorted P n D u g)):derives G (S.sorted Q n D u g).
Proof. apply and_intro;[eapply (T.auxiliary G P Q J.Typing _ E);eapply and_left;exact H|
 eapply (T.auxiliary G P Q J.Normal _ E);eapply and_right;exact H]. Defined.
Definition neutral G P Q B M r n D Cc x b (E:derives G (extension P Q)) (BM:derives G (Le B M))
 (H:derives G (N0.result P B r n D Cc x b)):derives G (N0.result Q M r n D Cc x b).
Proof.
 pose proof (renaming _ _ Datatypes.S E) as PE;rewrite extension_rename in PE.
 pose proof (renaming _ _ Datatypes.S BM) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite N0.result_rename.
 apply (ex_intro _ _ (Var 0));unfold inst,N0.result,BEx;cbn [subst_formula subst_term replace_zero];
 rewrite N0.value_subst,parameters_inst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[eapply and_left;apply here|apply under;exact PB]|].
 apply and_intro;[eapply worker;[apply under;exact PE|eapply and_left;eapply and_right;apply here]|
 eapply sorted;[eapply inclusion;apply under;exact PE|do 2 eapply and_right;apply here]].
Defined.
Definition pair_values G P Q r n D Ann t V x g v T0 (E:derives G (extension P Q))
 (H:derives G (P0.value P r n D Ann t V x g v T0)):derives G (P0.value Q r n D Ann t V x g v T0).
Proof.
 pose proof (inclusion G P Q E) as IN;apply and_intro;[|eapply sorted;[exact IN|eapply and_right;exact H]].
 apply and_left in H.
 do 2 (apply and_intro;[eapply (worker G P Q W.SubstituteForm _ E);eapply and_left;exact H|apply and_right in H]).
 apply and_intro;[eapply (worker G P Q W.Apply _ E);eapply and_left;exact H|apply and_right in H].
 apply and_intro;[eapply (T.auxiliary G P Q J.Typing _ IN);eapply and_left;exact H|
 eapply (T.auxiliary G P Q J.Normal _ IN);eapply and_right;exact H].
Defined.
Definition paired G P Q B M r n D Ann t V x g (E:derives G (extension P Q)) (BM:derives G (Le B M))
 (H:derives G (P0.result P B r n D Ann t V x g)):derives G (P0.result Q M r n D Ann t V x g).
Proof.
 pose proof (push 2 B G _ E) as PE;unfold raise in PE;rewrite extension_rename in PE.
 pose proof (push 2 B G _ BM) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite P0.result_rename.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>Var 0|_=>Var 1 end)).
 - intros [|[|i]] K;try lia.
   + eapply transitive;[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 0 ltac:(lia))|apply under;exact PB].
   + eapply transitive;[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 1 ltac:(lia))|apply under;exact PB].
 - rewrite P0.value_subst,parameters_assign,!assign_up;cbn [subst_term];eapply pair_values;[apply under;exact PE|apply here].
Defined.
End ArithmeticTypedSourceWorkerTransfer.
Print Assumptions ArithmeticTypedSourceWorkerTransfer.images.
Print Assumptions ArithmeticTypedSourceWorkerTransfer.paired.
Print Assumptions ArithmeticTypedSourceWorkerTransfer.neutral.

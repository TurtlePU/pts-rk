(** Simultaneous replacement inputs for a parallel development. The function,
    its whole dependent product, and its argument are prepared in one compact
    raw table. Their scopes come from the actual finite normalized typings. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticFiniteSetActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticUniformRawReplacement ArithmeticBoundedRawTransfer ArithmeticBinaryConstructors ArithmeticHereditaryFacts
 ArithmeticRawReplacementProgram ArithmeticTypingScopes ArithmeticNormalCallBounds ArithmeticScopeCarrier
 ArithmeticCallBounds ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticRawReplacementNodeView
 ArithmeticReadbackNodeCases ArithmeticContextInsertionSyntax ArithmeticWitnessAssignments ArithmeticFusedZeroBinderPrice ArithmeticOriginalModelExistence ArithmeticWorkerBodyRankOneResult ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSyntax ArithmeticHornModelSubstitution ArithmeticDigitSubstitution ArithmeticRelativeHornActions.
Module ArithmeticWorkerBodyParallelInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Ltac select H:=ArithmeticWorkerBodyRankOneResult.select_from H.
Definition size:=ArithmeticUniformRawReplacement.size.
Definition item w R T n E t:=ArithmeticBoundedRawTransfer.certificate w (size w) R (size w) T n E t.
Definition entries w R T n E f u A B:=And (item w R T n E f)
 (And (item w R T n E (binary TPi A B)) (item w R T n E u)).
Lemma entries_rename w R T n E f u A B rho : rename_formula rho (entries w R T n E f u A B)=
 entries (rename_term rho w) (rename_term rho R) (rename_term rho T) (rename_term rho n) (rename_term rho E)
 (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho B).
Proof. unfold entries,item,size;cbn [rename_formula];rewrite !ArithmeticBoundedRawTransfer.certificate_rename,
 ArithmeticUniformRawReplacement.size_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition data P Q w r k C n D E f u A B:=
 And (conditions P) (And (conditions Q)
 (And (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound P) (syntax_bound P))) (syntax_bound Q))
 (And (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound P) (syntax_bound P)) (Add (normal_bound P) (syntax_bound P))) (normal_bound Q))
 (And (environment P Q r k C n D E) (And (typing P k C f (binary TPi A B)) (And (typing P k C u A)
 (And (Le k w) (And (Le n w) (And (Le E w) (And (Le (binary TApp f u) w) (Le (binary TPi A B) w))))))))))).
Lemma data_rename P Q w r k C n D E f u A B rho : rename_formula rho (data P Q w r k C n D E f u A B)=
 data (rename_parameters rho P) (rename_parameters rho Q) (rename_term rho w) (rename_term rho r) (rename_term rho k) (rename_term rho C)
 (rename_term rho n) (rename_term rho D) (rename_term rho E) (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho B).
Proof. unfold data;cbn [rename_formula rename_term];rewrite !conditions_rename,environment_rename,!typing_rename,
 !ArithmeticBinaryConstructors.binary_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename;reflexivity. Qed.

Definition term G Q w n k E t R T (M:derives G (conditions Q))
 (H:derives G (scoped Q n k E)) (S:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [k;t]))
 (N:derives G (Le n w)) (K:derives G (Le k w)) (BE:derives G (Le E w)) (BT:derives G (Le t w))
 (MR:derives G (model (size w) R (Succ (size w))))
 (MT:derives G (ArithmeticRawReplacementProgram.model (size w) R (Succ (size w)) T (Succ (size w)))):
 derives G (item w R T n E t).
Proof.
 unfold item;apply (ArithmeticBoundedRawTransfer.total G (syntax_bound Q) (syntax_table Q) (worker_bound Q) (worker_table Q) w (size w) R (size w) T n k E t);
 [|exact MR|exact MT|apply reflexive|apply reflexive].
 unfold ArithmeticUniformRawReplacement.inputs;repeat first [exact (original_model G Q M)|exact (worker_model G Q M)|assumption|apply and_intro].
Defined.

Definition joint G P Q w r k C n D E f u A B R T (H:derives G (data P Q w r k C n D E f u A B))
 (MR:derives G (model (size w) R (Succ (size w))))
 (MT:derives G (ArithmeticRawReplacementProgram.model (size w) R (Succ (size w)) T (Succ (size w)))):
 derives G (entries w R T n E f u A B).
Proof.
 unfold data in H.
 assert (MP:derives G (conditions P)) by (select H).
 assert (MQ:derives G (conditions Q)) by (select H).
 assert (Env:derives G (environment P Q r k C n D E)) by (select H).
 pose proof (and_left _ _ _ Env) as ES.
 pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound P) (syntax_bound P) (syntax_bound Q) (normal_bound Q) (syntax_table P) (syntax_table Q) (normal_table P) (normal_table Q) k C f (binary TPi A B)
   ltac:(select H) ltac:(select H) (original_model _ _ MP) (original_model _ _ MQ)
   (normal_model _ _ MP) (normal_model _ _ MQ) ltac:(select H)) as FS.
 pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound P) (syntax_bound P) (syntax_bound Q) (normal_bound Q) (syntax_table P) (syntax_table Q) (normal_table P) (normal_table Q) k C u A
   ltac:(select H) ltac:(select H) (original_model _ _ MP) (original_model _ _ MQ)
   (normal_model _ _ MP) (normal_model _ _ MQ) ltac:(select H)) as US.
 assert (small:derives G (Le (binary TApp f u) w)) by (select H).
 assert (bf:derives G (Le f w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact small]).
 assert (bu:derives G (Le u w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact small]).
 unfold entries;apply and_intro;[|apply and_intro];
 (eapply (term _ Q w n k E);[exact MQ|exact ES|first [select FS|select US]|select H|select H|select H|first [assumption|select H]|exact MR|exact MT]).
Defined.

Definition package w n E f u A B:=exists_block 2 (capacity (Succ (size w)))
 (And (model (size (up 2 w)) (Var 1) (Succ (size (up 2 w))))
 (And (ArithmeticRawReplacementProgram.model (size (up 2 w)) (Var 1) (Succ (size (up 2 w))) (Var 0) (Succ (size (up 2 w))))
 (entries (up 2 w) (Var 1) (Var 0) (up 2 n) (up 2 E) (up 2 f) (up 2 u) (up 2 A) (up 2 B)))).
Definition product G w R T n E A B v (M:derives G (ArithmeticRawReplacementProgram.model (size w) R (Succ (size w)) T (Succ (size w))))
 (F:derives G (ArithmeticRawReplacementProgram.fact T (Succ (size w)) ArithmeticRawReplacementProgram.Replace [n;E;binary TPi A B;v])):
 derives G (ArithmeticRawReplacementNodeView.result PiNode (size w) T n E A B v).
Proof. exact (ArithmeticRawReplacementNodeView.node_view G PiNode _ _ _ _ _ _ _ _ _ M F). Defined.

Definition stored w R T n E f u A B:=And (model (size w) R (Succ (size w)))
 (And (ArithmeticRawReplacementProgram.model (size w) R (Succ (size w)) T (Succ (size w)))
 (entries w R T n E f u A B)).
Lemma stored_subst w R T n E f u A B rho : subst_formula rho (stored w R T n E f u A B)=stored (subst_term rho w)
 (subst_term rho R) (subst_term rho T) (subst_term rho n) (subst_term rho E) (subst_term rho f) (subst_term rho u)
 (subst_term rho A) (subst_term rho B).
Proof. unfold stored,entries,item,size;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticRawReplacementProgram.model_subst,
 !ArithmeticBoundedRawTransfer.certificate_subst;cbn [subst_term];rewrite ArithmeticUniformRawReplacement.size_subst,
 ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma package_rename w n E f u A B rho: rename_formula rho (package w n E f u A B)=package (rename_term rho w) (rename_term rho n)
 (rename_term rho E) (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho B).
Proof. unfold package,size;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold capacity;cbn [rename_formula rename_term];
 rewrite model_rename,ArithmeticRawReplacementProgram.model_rename,entries_rename;cbn [rename_term];rewrite !ArithmeticUniformRawReplacement.size_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G w R T n E f u A B (BR:derives G (Le R (capacity (Succ (size w)))))
 (BT:derives G (Le T (capacity (Succ (size w))))) (F:derives G (stored w R T n E f u A B)):
 derives G (package w n E f u A B).
Proof.
 unfold package;change (derives G (exists_block 2 (capacity (Succ (size w))) (stored (up 2 w) (Var 1) (Var 0)
 (up 2 n) (up 2 E) (up 2 f) (up 2 u) (up 2 A) (up 2 B)))).
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>T|_=>R end)).
 - intros [|[|i]] H;[exact BT|exact BR|lia].
 - rewrite stored_subst,!ArithmeticLocalAssignments.assign_up;exact F.
Defined.
Definition after_original G P Q w r k C n D E f u A B R (H:derives G (data P Q w r k C n D E f u A B))
 (MR:derives G (model (size w) R (Succ (size w)))) (BR:derives G (Le R (capacity (Succ (size w))))):
 derives G (package w n E f u A B).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as I;rewrite data_rename in I.
 pose proof (renaming _ _ Datatypes.S MR) as M1;rewrite model_rename in M1.
 pose proof (renaming _ _ Datatypes.S BR) as B1;cbn [rename_formula capacity rename_term] in B1.
 pose proof (ArithmeticRawReplacementProgram.exists_model G (size w) R (Succ (size w)) (Succ (size w))) as X.
 unfold BEx,shift_term,size,capacity in X;cbn [rename_term] in X;rewrite !ArithmeticUniformRawReplacement.size_rename in X.
 unfold size in M1,B1;cbn [rename_term] in M1;rewrite !ArithmeticUniformRawReplacement.size_rename in M1,B1.
 eapply ex_elim;[exact X|]. unfold shift_formula;rewrite package_rename.
 eapply pack;[apply under;exact B1|eapply and_left;apply here|].
 unfold stored;apply and_intro;[apply under;exact M1|apply and_intro;[eapply and_right;apply here|]].
 eapply joint;[apply under;exact I|apply under;exact M1|eapply and_right;apply here].
Defined.
Definition chosen G P Q w r k C n D E f u A B (H:derives G (data P Q w r k C n D E f u A B)):
 derives G (package w n E f u A B).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as I;rewrite data_rename in I.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (size w) (Succ (size w))) as X.
 unfold BEx,shift_term,size,capacity in X;cbn [rename_term] in X;rewrite !ArithmeticUniformRawReplacement.size_rename in X.
 eapply ex_elim;[exact X|]. unfold shift_formula;rewrite package_rename.
 eapply after_original;[apply under;exact I|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition size_bound G w:derives G (Le (size w) (ArithmeticTermTowerBounds.iterate 304 w)).
Proof. apply ArithmeticFusedZeroBinderPrice.size_bound,reflexive. Defined.
End ArithmeticWorkerBodyParallelInputs.
Print Assumptions ArithmeticWorkerBodyParallelInputs.joint.
Print Assumptions ArithmeticWorkerBodyParallelInputs.product.
Print Assumptions ArithmeticWorkerBodyParallelInputs.chosen.
Print Assumptions ArithmeticWorkerBodyParallelInputs.size_bound.

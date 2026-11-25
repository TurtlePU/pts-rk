(** Each generated output carries its original scope, sort support, and node-count bound in explicit finite tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermNodesProgram ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticParallelPassBounds ArithmeticBoundedTermNodes ArithmeticWorkerBodySortCodeSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticFactTransport.
Module ArithmeticParallelPassData.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Definition scope w p n t:=fact (p 2) (Succ (scopes w)) Scope [n;t].
Definition support w p t:=ArithmeticWorkerBodySortSupport.fact (sorts w) (p 6) (literals w) t.
Definition count w p b t:=ArithmeticBoundedTermNodes.entry (nodes w) (p 5) b t.
Definition run w p n t v:=ArithmeticWorkerBodyParallelProgram.pass (runs w) (p 4) n t v.
Definition point w p n t v:=And (run w p n t v) (And (scope w p n v) (And (support w p v) (count w p (weight w t) v))).
Definition next w p n t:=BEx (output w) (point (shift_term w) (acted Datatypes.S p) (shift_term n) (shift_term t) (Var 0)).
Definition all_data w p n t v:=And (Le v (output w)) (point w p n t v).
Lemma scope_rename w p n t f:rename_formula f (scope w p n t)=scope (rename_term f w) (acted f p) (rename_term f n) (rename_term f t).
Proof. unfold scope;rewrite fact_rename;cbn [map rename_term];rewrite scopes_rename;reflexivity. Qed.
Lemma support_rename w p t f:rename_formula f (support w p t)=support (rename_term f w) (acted f p) (rename_term f t).
Proof. unfold support;rewrite ArithmeticWorkerBodySortSupport.fact_rename;cbn [map rename_term];rewrite sorts_rename;reflexivity. Qed.
Lemma count_rename w p b t f:rename_formula f (count w p b t)=count (rename_term f w) (acted f p) (rename_term f b) (rename_term f t).
Proof. unfold count;rewrite ArithmeticBoundedTermNodes.entry_rename;cbn [map rename_term];rewrite nodes_rename;reflexivity. Qed.
Lemma run_rename w p n t v f:rename_formula f (run w p n t v)=run (rename_term f w) (acted f p) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold run;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename;cbn [map rename_term];rewrite runs_rename;reflexivity. Qed.
Lemma point_rename w p n t v f:rename_formula f (point w p n t v)=point (rename_term f w) (acted f p) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite run_rename,scope_rename,support_rename,count_rename;reflexivity. Qed.
Lemma scope_subst w p n t f:subst_formula f (scope w p n t)=scope (subst_term f w) (fun j=>subst_term f (p j)) (subst_term f n) (subst_term f t).
Proof. unfold scope;rewrite fact_subst;cbn [map subst_term];rewrite scopes_subst;reflexivity. Qed.
Lemma support_subst w p t f:subst_formula f (support w p t)=support (subst_term f w) (fun j=>subst_term f (p j)) (subst_term f t).
Proof. unfold support;rewrite ArithmeticWorkerBodySortSupport.fact_subst;cbn [map subst_term];rewrite sorts_subst;reflexivity. Qed.
Lemma count_subst w p b t f:subst_formula f (count w p b t)=count (subst_term f w) (fun j=>subst_term f (p j)) (subst_term f b) (subst_term f t).
Proof. unfold count;rewrite ArithmeticBoundedTermNodes.entry_subst;cbn [map subst_term];rewrite nodes_subst;reflexivity. Qed.
Lemma run_subst w p n t v f:subst_formula f (run w p n t v)=run (subst_term f w) (fun j=>subst_term f (p j)) (subst_term f n) (subst_term f t) (subst_term f v).
Proof. unfold run;rewrite ArithmeticWorkerBodyParallelProgram.pass_subst;cbn [map subst_term];rewrite runs_subst;reflexivity. Qed.
Lemma point_subst w p n t v f:subst_formula f (point w p n t v)=point (subst_term f w) (fun j=>subst_term f (p j)) (subst_term f n) (subst_term f t) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite run_subst,scope_subst,support_subst,count_subst;reflexivity. Qed.
Lemma point_ext w p q n t v (F:forall j,p j=q j):point w p n t v=point w q n t v.
Proof. unfold point,scope,support,count,run;rewrite !F;reflexivity. Qed.
Lemma next_rename w p n t f:rename_formula f (next w p n t)=next (rename_term f w) (acted f p) (rename_term f n) (rename_term f t).
Proof. unfold next,BEx;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift,ArithmeticWorkerBodyRankOneResult.code_rename;
 f_equal;f_equal;apply point_ext;intro j;unfold acted;apply rename_shift. Qed.
Lemma next_subst w p n t f:subst_formula f (next w p n t)=next (subst_term f w) (fun j=>subst_term f (p j)) (subst_term f n) (subst_term f t).
Proof. unfold next,BEx;cbn [subst_formula subst_term];rewrite point_subst,!ArithmeticDigitSubstitution.lift_shift,ArithmeticWorkerBodyRankOneResult.code_subst;
 f_equal;f_equal;apply point_ext;intro j;unfold acted;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma all_data_rename w p n t v f:rename_formula f (all_data w p n t v)=all_data (rename_term f w) (acted f p) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold all_data;cbn [rename_formula];rewrite point_rename,ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma next_bounded w p n t:bounded (next w p n t).
Proof. unfold next,point,run,ArithmeticWorkerBodyParallelProgram.pass,scope,support,count;apply bounded_ex;repeat first [apply fact_bounded|apply ArithmeticWorkerBodySortSupport.fact_bounded|apply ArithmeticBoundedTermNodes.entry_bounded|apply bounded_and|constructor]. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition limit G w p n t v (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le t w))
 (S:derives G (scope w p n v)) (L:derives G (support w p v)) (C:derives G (count w p (weight w t) v)):derives G (Le v (output w)).
Proof.
 eapply (ArithmeticWorkerBodyRankOneResult.price G (scopes w) (p 2) (nodes w) (p 5) (sorts w) (p 6));[|exact S|exact L| |exact N].
 - unfold ArithmeticWorkerBodySortCodeSyntax.model;apply and_intro;[get M|apply and_intro;get M].
 - eapply ArithmeticBoundedTermNodes.enlarge;[apply weight_mass;exact B|exact C].
Defined.
Definition introduce G w p n t v (B:derives G (Le v (output w))) (P:derives G (point w p n t v)):derives G (next w p n t).
Proof.
 apply (ex_intro _ _ v);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite point_subst,!instantiate_shift_term;apply and_intro;[exact B|].
 erewrite point_ext;[exact P|intro j;unfold acted;apply instantiate_shift_term].
Defined.
Definition finish G w p n t v (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le t w)) (R:derives G (run w p n t v))
 (S:derives G (scope w p n v)) (L:derives G (support w p v)) (C:derives G (count w p (weight w t) v)):derives G (next w p n t).
Proof. eapply introduce;[exact (limit _ _ _ _ _ _ M N B S L C)|apply and_intro;[exact R|apply and_intro;[exact S|apply and_intro;assumption]]]. Defined.
Definition open_result G w p n t A (H:derives G (next w p n t))
 (C:forall J f v,ArithmeticSourceModelWitnesses.extends G J f->derives J (all_data (rename_term f w) (acted f p) (rename_term f n) (rename_term f t) v)->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact H|];eapply (C _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|].
 unfold all_data;apply and_intro;[unfold shift_term;rewrite <-ArithmeticWorkerBodyRankOneResult.code_rename;eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticParallelPassData.
Print Assumptions ArithmeticParallelPassData.finish.

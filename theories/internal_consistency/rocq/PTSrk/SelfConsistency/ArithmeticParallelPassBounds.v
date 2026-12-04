(** One finite set of carriers supports every subterm in a parallel pass.
    Raw substitution may first return a large code. Scope, support of sort
    literals and a count of nodes give the smaller bound used by the next
    application. No bound depends on a computed subterm. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermNodesProgram ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds.
Module ArithmeticParallelPassBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Definition weight w t:=ArithmeticWorkerBodyRankOneWeight.weight (Succ w) t.
Definition input w:=Add (Succ w) (output w).
Definition small w:=ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit (input w)).
Definition raw w:=Add (small w) (ArithmeticRawSubstitutionModelSyntax.target (small w)).
Definition region w:=Add (input w) (Add (raw w) (binary StructuralCodes.TApp (output w) (output w))).
Definition scopes w:=ArithmeticScopeCarrier.scope_limit (region w).
Definition forms w:=Add (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Normal [region w;region w])
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AtomicNormal [region w;region w]).
Definition runs w:=ArithmeticWorkerBodyParallelProgram.query (region w) (region w) (region w).
Definition nodes w:=ArithmeticTermNodesProgram.query (region w) (mass w).
Definition sorts w:=ArithmeticWorkerBodySortSupport.query (literals w) (region w).
Lemma input_rename w f:rename_term f (input w)=input (rename_term f w).
Proof. unfold input;cbn [rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma small_rename w f:rename_term f (small w)=small (rename_term f w).
Proof. unfold small;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,input_rename;reflexivity. Qed.
Lemma raw_rename w f:rename_term f (raw w)=raw (rename_term f w).
Proof. unfold raw;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,!small_rename;reflexivity. Qed.
Lemma region_rename w f:rename_term f (region w)=region (rename_term f w).
Proof. unfold region;cbn [rename_term];rewrite input_rename,raw_rename,binary_rename,ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma scopes_rename w f:rename_term f (scopes w)=scopes (rename_term f w).
Proof. unfold scopes;rewrite ArithmeticScopeCarrier.scope_limit_rename,region_rename;reflexivity. Qed.
Lemma forms_rename w f:rename_term f (forms w)=forms (rename_term f w).
Proof. unfold forms,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite region_rename;reflexivity. Qed.
Lemma runs_rename w f:rename_term f (runs w)=runs (rename_term f w).
Proof. unfold runs,ArithmeticWorkerBodyParallelProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite region_rename;reflexivity. Qed.
Lemma nodes_rename w f:rename_term f (nodes w)=nodes (rename_term f w).
Proof. unfold nodes,ArithmeticTermNodesProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite region_rename;reflexivity. Qed.
Lemma sorts_rename w f:rename_term f (sorts w)=sorts (rename_term f w).
Proof. unfold sorts,ArithmeticWorkerBodySortSupport.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite region_rename;reflexivity. Qed.
Lemma input_subst w f:subst_term f (input w)=input (subst_term f w).
Proof. unfold input;cbn [subst_term];rewrite ArithmeticWorkerBodyRankOneResult.code_subst;reflexivity. Qed.
Lemma small_subst w f:subst_term f (small w)=small (subst_term f w).
Proof. unfold small;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst,input_subst;reflexivity. Qed.
Lemma raw_subst w f:subst_term f (raw w)=raw (subst_term f w).
Proof. unfold raw;cbn [subst_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,!small_subst;reflexivity. Qed.
Lemma region_subst w f:subst_term f (region w)=region (subst_term f w).
Proof. unfold region;cbn [subst_term];rewrite input_subst,raw_subst,ArithmeticOffsetContextData.binary_subst,ArithmeticWorkerBodyRankOneResult.code_subst;reflexivity. Qed.
Lemma scopes_subst w f:subst_term f (scopes w)=scopes (subst_term f w).
Proof. unfold scopes;rewrite ArithmeticScopeCarrier.scope_limit_subst,region_subst;reflexivity. Qed.
Lemma forms_subst w f:subst_term f (forms w)=forms (subst_term f w).
Proof. unfold forms,ArithmeticNormalizedProgram.query;cbn [subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite region_subst;reflexivity. Qed.
Lemma runs_subst w f:subst_term f (runs w)=runs (subst_term f w).
Proof. unfold runs,ArithmeticWorkerBodyParallelProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite region_subst;reflexivity. Qed.
Lemma nodes_subst w f:subst_term f (nodes w)=nodes (subst_term f w).
Proof. unfold nodes,ArithmeticTermNodesProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite region_subst;reflexivity. Qed.
Lemma sorts_subst w f:subst_term f (sorts w)=sorts (subst_term f w).
Proof. unfold sorts,ArithmeticWorkerBodySortSupport.query;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite region_subst;reflexivity. Qed.
Definition ready w (p:nat->term):=And (model (small w) (p 0) (Succ (small w))) (And (model (raw w) (p 1) (Succ (raw w)))
 (And (model (scopes w) (p 2) (Succ (scopes w))) (And (ArithmeticNormalizedFacts.model (forms w) (p 2) (Succ (scopes w)) (p 3) (Succ (forms w)))
 (And (ArithmeticWorkerBodyParallelProgram.model (runs w) (p 1) (Succ (raw w)) (p 3) (Succ (forms w)) (p 4))
 (And (ArithmeticTermNodesProgram.model (nodes w) (p 5)) (ArithmeticWorkerBodySortSupport.model (sorts w) (p 6))))))).
Definition acted f (p:nat->term) i:=rename_term f (p i).
Lemma ready_rename w p f:rename_formula f (ready w p)=ready (rename_term f w) (acted f p).
Proof. unfold ready;cbn [rename_formula];rewrite !model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticWorkerBodyParallelProgram.model_rename,
 ArithmeticTermNodesProgram.model_rename,ArithmeticWorkerBodySortSupport.model_rename;cbn [rename_term];rewrite !small_rename,!raw_rename,!scopes_rename,!forms_rename,!runs_rename,!nodes_rename,!sorts_rename;reflexivity. Qed.
Local Notation left:=ArithmeticAdditionCancellation.extend_right.
Local Notation right:=ArithmeticDigitBounds.extend_left.
Definition scope_input G w n (N:derives G (Le n w)):derives G (Le (Succ n) (input w)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact N|apply left]. Defined.
Definition code_input G w:derives G (Le (output w) (input w)). Proof. apply right. Defined.
Definition input_region G w:derives G (Le (input w) (region w)). Proof. apply left. Defined.
Definition raw_region G w:derives G (Le (raw w) (region w)). Proof. eapply transitive;[|apply right];apply left. Defined.
Definition source_region G w:derives G (Le w (region w)).
Proof. eapply transitive;[|apply input_region];apply ArithmeticCallBounds.forget_successor,left. Defined.
Definition output_region G w:derives G (Le (output w) (region w)).
Proof. eapply transitive;[apply code_input|apply input_region]. Defined.
Definition node_region G w q a b (A:derives G (Le a (output w))) (B:derives G (Le b (output w))):
 derives G (Le (binary (tag q) a b) (region w)).
Proof. eapply transitive;[|eapply transitive;[|apply right];apply right].
 apply ArithmeticStructuralCallBounds.pair_monotone;[destruct q;apply ArithmeticTreeDeductions.numeral_order;cbn;lia|apply ArithmeticStructuralCallBounds.pair_monotone;assumption]. Defined.
Definition weight_mass G w t (T:derives G (Le t w)):derives G (Le (weight w t) (mass w)).
Proof. apply ArithmeticWorkerBodyRankOneWeight.monotone;apply ArithmeticOrderDeductions.successor_right;exact T. Defined.
Definition node_room G w t s (T:derives G (Le t (region w))) (S:derives G (Le s (mass w))):
 derives G (Le (ArithmeticTermNodesProgram.query t s) (nodes w)).
Proof. apply ArithmeticShiftNodesSyntax.query_monotone;assumption. Defined.
Definition sort_room G w t (T:derives G (Le t (region w))):derives G (Le (ArithmeticWorkerBodySortSupport.query (literals w) t) (sorts w)).
Proof. apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact T]. Defined.
Definition scope_room G w n t (N:derives G (Le n (region w))) (T:derives G (Le t (region w))):
 derives G (Le (invoke Scope [n;t]) (scopes w)).
Proof. apply ArithmeticScopeCarrier.field_limit;assumption. Defined.
Definition run_room G w n t u (N:derives G (Le n (region w))) (T:derives G (Le t (region w))) (U:derives G (Le u (region w))):
 derives G (Le (ArithmeticWorkerBodyParallelProgram.query n t u) (runs w)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[exact N|apply ArithmeticStructuralCallBounds.pair_monotone;[exact T|apply ArithmeticStructuralCallBounds.pair_monotone;[exact U|apply reflexive]]]. Defined.
End ArithmeticParallelPassBounds.
Print Assumptions ArithmeticParallelPassBounds.run_room.

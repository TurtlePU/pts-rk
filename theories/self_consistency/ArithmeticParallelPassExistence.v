(** A scoped input and its numerical bound alone provide the complete finite certificate for a greedy parallel sweep. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticClauseFormula ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticParallelPassBounds ArithmeticParallelPassInduction ArithmeticParallelPassModels ArithmeticParallelPassData ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier
 ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOriginalModelExistence ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution
 ArithmeticWorkerBodyParallelProgram ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWorkerConstructionModelActions ArithmeticLeastModelSubstitution ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticFiniteLeastRelation ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
Module ArithmeticParallelPassExistence.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelPassData.ArithmeticParallelPassData ArithmeticParallelPassModels.ArithmeticParallelPassModels.
Local Notation result:=ArithmeticParallelPassData.next.
Fixpoint space k w:=match k with 0=>Zero|Datatypes.S i=>Add (space i w) (bound i w) end.
Lemma space_rename k w f:rename_term f (space k w)=space k (rename_term f w).
Proof. induction k;cbn [space rename_term];[reflexivity|rewrite IHk,bound_rename;reflexivity]. Qed.
Definition room k G w i (I:i<k):derives G (Le (bound i w) (space k w)).
Proof. induction k as [|k IH];[lia|];cbn [space];destruct (Nat.eq_dec i k) as [->|E];[apply ArithmeticDigitBounds.extend_left|
 eapply transitive;[apply IH;lia|apply ArithmeticAdditionCancellation.extend_right]]. Defined.
Definition slots (a b c d e f g:term) (i:nat):=match i with 0=>a|1=>b|2=>c|3=>d|4=>e|5=>f|_=>g end.
Definition stored w a b c d e f g n t:=And (ready w (slots a b c d e f g)) (result w (slots a b c d e f g) n t).
Lemma pass_relation_subst V R m T d f : ArithmeticPositiveSyntax.substitute (lift_subst f) (ArithmeticWorkerBodyParallelProgram.relation V R m T d)=
 ArithmeticWorkerBodyParallelProgram.relation (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f d).
Proof. unfold ArithmeticWorkerBodyParallelProgram.relation;cbn [ArithmeticPositiveSyntax.substitute];rewrite !ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma pass_model_subst V R m T d H f : subst_formula f (ArithmeticWorkerBodyParallelProgram.model V R m T d H)=
 ArithmeticWorkerBodyParallelProgram.model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f d) (subst_term f H).
Proof. unfold ArithmeticWorkerBodyParallelProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,pass_relation_subst;reflexivity. Qed.
Lemma ready_subst w p s:subst_formula s (ready w p)=ready (subst_term s w) (fun i=>subst_term s (p i)).
Proof. unfold ready;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticWorkerConstructionModelActions.normalized_subst,
 pass_model_subst,ArithmeticTermNodesProgram.model_subst,ArithmeticWorkerBodySortSupport.model_subst;cbn [subst_term];
 rewrite !small_subst,!raw_subst,!scopes_subst,!forms_subst,!runs_subst,!nodes_subst,!sorts_subst;reflexivity. Qed.
Lemma stored_subst w a b c d e f g n t s:subst_formula s (stored w a b c d e f g n t)=stored (subst_term s w)
 (subst_term s a) (subst_term s b) (subst_term s c) (subst_term s d) (subst_term s e) (subst_term s f) (subst_term s g) (subst_term s n) (subst_term s t).
Proof. unfold stored;cbn [subst_formula];rewrite ready_subst,ArithmeticParallelPassData.next_subst;reflexivity. Qed.
Lemma stored_rename w a b c d e f g n t s:rename_formula s (stored w a b c d e f g n t)=stored (rename_term s w)
 (rename_term s a) (rename_term s b) (rename_term s c) (rename_term s d) (rename_term s e) (rename_term s f) (rename_term s g) (rename_term s n) (rename_term s t).
Proof. unfold stored;cbn [rename_formula];rewrite ready_rename,ArithmeticParallelPassData.next_rename;reflexivity. Qed.
Definition certificate w n t:=ArithmeticBoundedQuantifierBlocks.exists_block 7 (space 7 w) (stored (up 7 w) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (up 7 n) (up 7 t)).
Lemma certificate_rename w n t h:rename_formula h (certificate w n t)=certificate (rename_term h w) (rename_term h n) (rename_term h t).
Proof. unfold certificate;rewrite ArithmeticBoundedClauseSyntax.block_rename,space_rename,stored_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition scoped G S R w p n t (MR:derives G (model S R (Succ S))) (M:derives G (ready w p))
 (B:derives G (Le (Add n t) w)) (H:derives G (fact R (Succ S) Scope [n;t])):derives G (scope w p n t).
Proof.
 eapply (ArithmeticScopePolynomialRecovery.from_fields G S R _ (p 2) (input w));[exact MR|eapply and_left;do 2 eapply and_right;exact M| |exact H| |].
 - change (derives G (Le (small w) (scopes w))).
   eapply transitive;[|exact (ArithmeticCallBounds.call_field G Scope [region w;region w] 0)].
   eapply transitive;[|apply raw_region];apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|apply ArithmeticCallBounds.forget_successor,scope_input,reflexive];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B].
 - eapply transitive;[|apply ArithmeticCallBounds.forget_successor,scope_input,reflexive];eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B].
Defined.
Definition pack G w p n t (B:forall i,i<7->derives G (Le (p i) (bound i w)))
 (M:derives G (ready w p)) (H:derives G (result w p n t)):derives G (certificate w n t).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 7 _ _ p);[intros i I;eapply transitive;[apply B;exact I|apply room;exact I]|].
 rewrite stored_subst,!ArithmeticLocalAssignments.assign_up;unfold stored;apply and_intro;[exact M|].
 exact H.
Defined.
Theorem total G S R w n t (M:derives G (model S R (Succ S))) (B:derives G (Le (Add n t) w))
 (H:derives G (fact R (Succ S) Scope [n;t])):derives G (certificate w n t).
Proof.
 apply (all_tables G w);intros J f p m K T;rewrite certificate_rename.
 pose proof (m _ M) as M1;rewrite model_rename in M1;pose proof (m _ H) as H1;rewrite fact_rename in H1.
 pose proof (m _ B) as B1;cbn [rename_formula rename_term] in B1.
 eapply pack;[exact K|exact T|eapply ArithmeticParallelPassInduction.total;[exact T|exact B1|eapply scoped;[exact M1|exact T|exact B1|exact H1]]].
Qed.
End ArithmeticParallelPassExistence.
Print Assumptions ArithmeticParallelPassExistence.total.

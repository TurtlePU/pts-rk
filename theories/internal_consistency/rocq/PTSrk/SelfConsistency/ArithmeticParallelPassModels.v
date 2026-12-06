(** Finite least tables for an unrestricted parallel pass, constructed in dependency order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticOriginalModelExistence
 ArithmeticNormalizedModelExistence ArithmeticNormalizedFacts ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport
 ArithmeticParallelPassBounds ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider.
Module ArithmeticParallelPassModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation cap:=ArithmeticFiniteSetActions.capacity.
Local Notation extends:=ArithmeticSourceModelWitnesses.extends.
Definition size i w:=match i with | 0=>small w | 1=>raw w | 2=>scopes w | 3=>forms w | 4=>runs w | 5=>nodes w | 6=>sorts w | _=>Zero end.
Definition table i w (p:nat->term):=match i with | 0=>model (small w) (p 0) (Succ (small w)) | 1=>model (raw w) (p 1) (Succ (raw w)) | 2=>model (scopes w) (p 2) (Succ (scopes w)) | 3=>ArithmeticNormalizedFacts.model (forms w) (p 2) (Succ (scopes w)) (p 3) (Succ (forms w)) | 4=>ArithmeticWorkerBodyParallelProgram.model (runs w) (p 1) (Succ (raw w)) (p 3) (Succ (forms w)) (p 4) | 5=>ArithmeticTermNodesProgram.model (nodes w) (p 5) | 6=>ArithmeticWorkerBodySortSupport.model (sorts w) (p 6) | _=>Eq Zero Zero end.
Definition bound i w:=cap (Succ (size i w)).
Definition field i w p:=And (Le (p i) (bound i w)) (table i w p).
Definition put i (p:nat->term) j:=if Nat.eqb j i then Var 0 else shift_term (p j).
Lemma size_rename i w f:rename_term f (size i w)=size i (rename_term f w).
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn [size];[apply small_rename|apply raw_rename|apply scopes_rename|apply forms_rename|apply runs_rename|apply nodes_rename|apply sorts_rename|reflexivity]. Qed.
Lemma bound_rename i w f:rename_term f (bound i w)=bound i (rename_term f w).
Proof. unfold bound,cap;cbn [rename_term];rewrite size_rename;reflexivity. Qed.
Lemma table_rename i w p f:rename_formula f (table i w p)=table i (rename_term f w) (acted f p).
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn [table].
 - rewrite model_rename;cbn [rename_term];rewrite !small_rename;reflexivity.
 - rewrite model_rename;cbn [rename_term];rewrite !raw_rename;reflexivity.
 - rewrite model_rename;cbn [rename_term];rewrite !scopes_rename;reflexivity.
 - rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite !forms_rename,!scopes_rename;reflexivity.
 - rewrite ArithmeticWorkerBodyParallelProgram.model_rename;cbn [rename_term];rewrite !runs_rename,!raw_rename,!forms_rename;reflexivity.
 - rewrite ArithmeticTermNodesProgram.model_rename;cbn [rename_term];rewrite !nodes_rename;reflexivity.
 - rewrite ArithmeticWorkerBodySortSupport.model_rename;cbn [rename_term];rewrite !sorts_rename;reflexivity.
 - reflexivity.
Qed.
Lemma field_rename i w p f:rename_formula f (field i w p)=field i (rename_term f w) (acted f p).
Proof. unfold field;cbn [rename_formula];rewrite bound_rename,table_rename;reflexivity. Qed.
Lemma field_ext i w p q (E:forall j,j<=i->p j=q j):field i w p=field i w q.
Proof. unfold field;rewrite (E i) by lia;destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn [table];
 repeat match goal with |- context [p ?j]=>rewrite (E j) by lia end;reflexivity. Qed.
Definition fresh G i w p (I:i<7):derives G (BEx (bound i w) (table i (shift_term w) (put i p))).
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];[| | | | | | |lia].
 - pose proof (ArithmeticOriginalModelExistence.exists_model G (small w) (Succ (small w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !small_rename in H;exact H.
 - pose proof (ArithmeticOriginalModelExistence.exists_model G (raw w) (Succ (raw w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !raw_rename in H;exact H.
 - pose proof (ArithmeticOriginalModelExistence.exists_model G (scopes w) (Succ (scopes w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !scopes_rename in H;exact H.
 - pose proof (ArithmeticNormalizedModelExistence.exists_model G (forms w) (p 2) (Succ (scopes w)) (Succ (forms w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !forms_rename,!scopes_rename in H;exact H.
 - pose proof (ArithmeticWorkerBodyParallelProgram.exists_model G (runs w) (p 1) (Succ (raw w)) (p 3) (Succ (forms w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !runs_rename,!raw_rename,!forms_rename in H;exact H.
 - pose proof (ArithmeticTermNodesProgram.exists_model G (nodes w)) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !nodes_rename in H;exact H.
 - pose proof (ArithmeticWorkerBodySortSupport.exists_model G (sorts w)) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !sorts_rename in H;exact H.
Defined.
Definition choose G w k X (lim:k<=7)
 (step:forall J f p,extends G J f->(forall i,i<k->derives J (field i (rename_term f w) p))->derives J (rename_formula f X)):derives G X.
Proof.
 induction k as [|k IH].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity X);apply (step G (fun i=>i) (fun _=>Zero)).
   + intros F H;rewrite ArithmeticInductionSyntax.rename_identity;exact H.
   + intros i Hi;lia.
 - apply IH;[lia|]. intros K f p m previous.
   pose proof (fresh K k (rename_term f w) p ltac:(lia)) as L.
   eapply ex_elim;[exact L|].
   unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply (step _ (fun i=>Datatypes.S (f i)) (put k p)).
   + exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m (ArithmeticSourceModelWitnesses.under_binder _ _)).
   + intros i Hi;rewrite <-(rename_term_comp w Datatypes.S f).
     destruct (Nat.eq_dec i k) as [->|different].
     * assert (D:put k p k=Var 0) by (unfold put;rewrite Nat.eqb_refl;reflexivity).
       unfold field;rewrite D,<-(bound_rename k (rename_term f w) Datatypes.S);apply here.
     * pose proof (renaming _ _ Datatypes.S (previous i ltac:(lia))) as T;rewrite field_rename in T.
       rewrite <-(field_ext i _ (acted Datatypes.S p));[apply under;exact T|].
       intros j Hj;assert (D:(j =? k)=false) by (apply Nat.eqb_neq;lia);unfold put,acted;rewrite D;reflexivity.
Defined.
Definition all_tables G w X
 (step:forall J f p,extends G J f->(forall i,i<7->derives J (Le (p i) (bound i (rename_term f w))))->
 derives J (ready (rename_term f w) p)->derives J (rename_formula f X)):derives G X.
Proof. apply (choose G w 7 X ltac:(lia));intros J f p m H;apply (step J f p m).
 - intros i I;eapply and_left;exact (H i I).
 - unfold ready;repeat apply and_intro;
 first [exact (and_right _ _ _ (H 0 ltac:(lia)))|exact (and_right _ _ _ (H 1 ltac:(lia)))|exact (and_right _ _ _ (H 2 ltac:(lia)))|exact (and_right _ _ _ (H 3 ltac:(lia)))|exact (and_right _ _ _ (H 4 ltac:(lia)))|exact (and_right _ _ _ (H 5 ltac:(lia)))|exact (and_right _ _ _ (H 6 ltac:(lia)))].
Defined.
End ArithmeticParallelPassModels.
Print Assumptions ArithmeticParallelPassModels.all_tables.

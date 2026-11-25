(** Choose all six finite local tables, then discharge the scoped square
    in arbitrary supplied source-scope, substitution and destination models.
    Only their public sizes and their least-model certificates are needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticSuperdevelopment ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticParallelPassModels ArithmeticParallelPassBounds ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSquareEntry ArithmeticSuperdevelopmentSquareClosure ArithmeticSuperdevelopmentSubstitutionSupplyBudget ArithmeticSuperdevelopmentSubstitutionSupplyFrame.
Module ArithmeticSuperdevelopmentSubstitutionSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionSupplyBudget.ArithmeticSuperdevelopmentSubstitutionSupplyBudget ArithmeticSuperdevelopmentSubstitutionSupplyFrame.ArithmeticSuperdevelopmentSubstitutionSupplyFrame.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation put:=ArithmeticParallelPassModels.put.
Local Abbreviation acted:=ArithmeticParallelPassBounds.acted.
Definition size i w A:=match i with 0|1=>compact w|2=>scopes w|3=>raw w|4=>nodes w A|5=>sorts w|_=>Zero end.
Lemma table_rename i w A p f:rename_formula f (table i w A p)=table i (rename_term f w) (rename_term f A) (acted f p).
Proof. destruct i as [|[|[|[|[|[|i]]]]]];cbn [table].
 - rewrite ArithmeticCheckerFacts.model_rename;cbn [rename_term];rewrite !compact_rename;reflexivity.
 - rewrite ArithmeticSuperdevelopment.model_rename;cbn [rename_term];rewrite !compact_rename;reflexivity.
 - rewrite ArithmeticCheckerFacts.model_rename;cbn [rename_term];rewrite !scopes_rename;reflexivity.
 - rewrite ArithmeticCheckerFacts.model_rename;cbn [rename_term];rewrite !raw_rename;reflexivity.
 - rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename;reflexivity.
 - rewrite ArithmeticWorkerBodySortSupport.model_rename,sorts_rename;reflexivity.
 - reflexivity.
Qed.
Lemma table_ext i w A p q (E:forall j,j<=i->p j=q j):table i w A p=table i w A q.
Proof. destruct i as [|[|[|[|[|[|i]]]]]];cbn [table];repeat match goal with |-context [p ?j]=>rewrite (E j) by lia end;reflexivity. Qed.
Definition fresh G i w A p (I:i<6):derives G (BEx (cap (Succ (size i w A))) (table i (shift_term w) (shift_term A) (put i p))).
Proof. destruct i as [|[|[|[|[|[|i]]]]]];[| | | | | |lia].
 - pose proof (ArithmeticOriginalModelExistence.exists_model G (compact w) (Succ (compact w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !compact_rename in H;exact H.
 - pose proof (ArithmeticSuperdevelopment.exists_model G (compact w) (p 0) (Succ (compact w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !compact_rename in H;exact H.
 - pose proof (ArithmeticOriginalModelExistence.exists_model G (scopes w) (Succ (scopes w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !scopes_rename in H;exact H.
 - pose proof (ArithmeticOriginalModelExistence.exists_model G (raw w) (Succ (raw w))) as H;unfold shift_term in H;cbn [rename_term] in H;rewrite !raw_rename in H;exact H.
 - pose proof (ArithmeticTermNodesProgram.exists_model G (nodes w A)) as H;unfold shift_term in H;rewrite nodes_rename in H;exact H.
 - pose proof (ArithmeticWorkerBodySortSupport.exists_model G (sorts w)) as H;unfold shift_term in H;rewrite sorts_rename in H;exact H.
Defined.
Definition choose G w A k X (lim:k<=6)
 (step:forall J f p,move G J f->(forall i,i<k->derives J (table i (rename_term f w) (rename_term f A) p))->derives J (rename_formula f X)):derives G X.
Proof.
 induction k as [|k IH].
 - rewrite <-(ArithmeticInductionSyntax.rename_identity X);apply (step G (fun i=>i) (fun _=>Zero)).
   + intros F H;rewrite ArithmeticInductionSyntax.rename_identity;exact H.
   + intros i Hi;lia.
 - apply IH;[lia|];intros K f p mv previous.
   eapply ex_elim;[exact (fresh K k (rename_term f w) (rename_term f A) p ltac:(lia))|].
   unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply (step _ (fun i=>S (f i)) (put k p)).
   + exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv (ArithmeticSourceModelWitnesses.under_binder _ _)).
   + intros i Hi;rewrite <-(rename_term_comp w S f),<-(rename_term_comp A S f).
     destruct (Nat.eq_dec i k) as [->|different].
     * eapply and_right;apply here.
     * pose proof (renaming _ _ S (previous i ltac:(lia))) as T;rewrite table_rename in T.
       rewrite <-(table_ext i _ _ (acted S p));[apply under;exact T|].
       intros j Hj;assert (D:(j =? k)=false) by (apply Nat.eqb_neq;lia);unfold put,acted;rewrite D;reflexivity.
Defined.
Definition limit L:=room (ArithmeticSuperdevelopmentSquareEntry.width L).
Lemma limit_rename L f:rename_term f (limit L)=limit (rename_term f L).
Proof. unfold limit;rewrite room_rename;reflexivity. Qed.
Theorem square G L A T B R V D (S0:derives G (check A T (Succ A))) (Raw:derives G (check B R (Succ B))) (Super:derives G (graph V R (Succ B) D))
 (sa:derives G (Le (limit L) A)) (sb:derives G (Le (limit L) B)) (sv:derives G (Le (limit L) V)):
 derives G (ArithmeticSuperdevelopmentSquareAt.law V D R (Succ B) T (Succ A) L).
Proof.
 pose (w:=ArithmeticSuperdevelopmentSquareEntry.width L).
 eapply (choose G w A 6 _ ltac:(lia));intros K f q mv tables;rewrite ArithmeticSuperdevelopmentSquareAt.law_rename;cbn [rename_term].
 pose (p:=slots (rename_term f w) (rename_term f A) (rename_term f T) (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f D) q).
 pose proof (mv _ sa) as a;cbn [rename_formula] in a;rewrite limit_rename in a.
 pose proof (mv _ sb) as b;cbn [rename_formula] in b;rewrite limit_rename in b.
 pose proof (mv _ sv) as v;cbn [rename_formula] in v;rewrite limit_rename in v.
 eapply (ArithmeticSuperdevelopmentSquareClosure.square K p (rename_term f L)).
 - eapply frame;[pose proof (mv _ S0) as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h|pose proof (mv _ Raw) as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h|pose proof (mv _ Super) as h;rewrite ArithmeticSuperdevelopment.model_rename in h;exact h|exact a|exact b|exact v|exact tables].
 - apply and_intro;[apply reflexive|exact (entry_bounds K (rename_term f w) (rename_term f V) (rename_term f B) v b)].
Qed.
End ArithmeticSuperdevelopmentSubstitutionSupply.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionSupply.square.

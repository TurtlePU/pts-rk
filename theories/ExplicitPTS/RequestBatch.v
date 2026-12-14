From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMExpressions PRAMColumns.
Import ListNotations.

(** Consecutive output banks receive expressions over an earlier bank
    range. All outputs therefore see the same version of their inputs. *)
Fixpoint batch n start es:=match es with []=>[]|e::tail=>Put n start e::batch n (S start) tail end.
Lemma other n start es m p:p<start \/ start+length es<=p->forall i,
 execute_columns (batch n start es) m p i=m p i.
Proof. revert start m;induction es as [|e es IH];intros start m O i;cbn [batch execute_columns];auto.
 cbn [length] in O;rewrite IH by lia;unfold update,assign;cbn [port];rewrite (proj2 (Nat.eqb_neq start p) ltac:(lia));reflexivity. Qed.
Lemma safe_mono b c e:b<=c->safe b e->safe c e.
Proof. intros H;induction e;cbn [safe];intuition lia. Qed.
Lemma computes n b start es m:b<=start->Forall (safe b) es->forall j e,nth_error es j=Some e->forall i,i<n->
 execute_columns (batch n start es) m (start+j) i=value m i e.
Proof. intros B OK;revert start B m;induction OK as [|e es K Valid IH];intros start B m [|j] f F i I;cbn [nth_error] in F;try discriminate.
 - injection F as <-;cbn [batch execute_columns];rewrite Nat.add_0_r,other by lia;unfold update,assign,padded;cbn [port count formula];now rewrite Nat.eqb_refl,(proj2 (Nat.ltb_lt _ _) I).
 - cbn [batch execute_columns];replace (start+S j) with (S start+j) by lia;rewrite (IH (S start) ltac:(lia) _ j f F i I).
   apply (agree b);[rewrite Forall_forall in Valid;apply Valid;now apply nth_error_In in F|].
   intros p P k;unfold update,assign;cbn [port];rewrite (proj2 (Nat.eqb_neq start p) ltac:(lia));reflexivity.
Qed.
Lemma allowed_batch n b start es w:b<=w->start+length es<=w->Forall (safe b) es->Forall (allowed w) (batch n start es).
Proof. intros B;revert start;induction es as [|e es IH];intros start H S;cbn [batch];constructor;inversion S;subst;cbn [length] in H.
 - split;[cbn;lia|apply (safe_mono b);assumption].
 - apply IH;[lia|assumption]. Qed.
Lemma mass n start es:Forall (fun op=>count op<=n) (batch n start es).
Proof. revert start;induction es;intros;cbn [batch];constructor;auto. Qed.
Definition fee es:=fold_right (fun e z=>8*size e+4+z) 0 es.
Lemma batch_cost n start es:total (batch n start es)=fee es.
Proof. revert start;induction es;intros;cbn [batch total fee fold_right weight formula];auto;now rewrite <-IHes with (start:=S start). Qed.
Theorem publish n b start es w m:b<=w->start+length es<=w->b<=start->Forall (safe b) es->
 let cs:=commands w (batch n start es) in let z:=run cs m in
 (forall j e,nth_error es j=Some e->forall i,i<n->z (start+j) i=value m i e) /\
 (forall p,p<w->(p<start \/start+length es<=p)->forall i,z p i=m p i) /\
 Forall legal_stage (history cs m) /\effort cs<=n*fee es /\time cs<=fee es.
Proof. intros BW SW B K cs z;destruct (columns_linked w (batch n start es) m m (allowed_batch n b start es w BW SW K) (fun _ _ _=>eq_refl)) as [L A];fold cs z in L,A.
 split;[intros j e J i I;rewrite A by (assert (j<length es) by (apply nth_error_Some;congruence);lia);now apply (computes n b)|].
 split;[intros;rewrite A by assumption;apply other;assumption|];split;auto;pose proof (columns_cost w n (batch n start es) (mass n start es)) as C;now rewrite batch_cost in C.
Qed.

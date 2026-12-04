(** Every ORIGINAL beta step lifts through erasure to exactly one counted
    memory beta step, with any required Keep propagation costing zero.
    Annotations and stored garbage are preserved by the contextual lifting. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
 PositiveNormalizationMemoryReduction PositiveNormalizationReductionProfile.

Module PositiveNormalizationMemoryLifting.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
 PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
 PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Lemma walk_map m n(F:memory m->memory n):
 (forall k x y,memory_step m k x y->memory_step n k(F x)(F y))->
 forall k x y,memory_walk m k x y->memory_walk n k(F x)(F y).
Proof.
 intros HF k x y H;induction H;[constructor|].
 eapply mw_step;[apply HF;exact H|exact IHmemory_walk].
Qed.

Lemma walk_trans n k l(t u v:memory n):
 memory_walk n k t u->memory_walk n l u v->memory_walk n(k+l)t v.
Proof.
 intros H;revert l v;induction H;intros m z Hz;[exact Hz|].
 replace(k+l+m)with(k+(l+m))by lia.
 eapply mw_step;[exact H|now apply IHmemory_walk].
Qed.

Lemma lambda_apply_walk n(f:memory n):forall u,
 isLambda(erase f)=true->memory_walk n 1(MApp f u)(memory_apply f u).
Proof.
 induction f;intros u H;cbn[erase isLambda]in H;try discriminate.
 - change(memory_walk n(1+0)(MApp(MLam f1 f2)u)
     (Keep(Keep(Keep(memory_subst f2 u)f1)u)(MSort 0))).
   eapply mw_step;constructor.
 - change(memory_walk n(0+1)(MApp(Keep f1 f2)u)(Keep(memory_apply f1 u)f2)).
   eapply mw_step;[apply ms_admin|].
   eapply(walk_map _ _ (fun x=>Keep x f2));[|apply IHf1;exact H].
   intros k x y HS;now apply ms_keep_l.
Qed.

Theorem original_step_lifts n(M:memory n):forall u,
 step nat n(erase M)u->exists N,erase N=u /\ memory_walk n 1 M N.
Proof.
 induction M;intros v HS;cbn[erase]in HS.
 - inversion HS.
 - inversion HS;subst.
   + match goal with H:step nat _ (erase M1) ?v'|-_=>
       destruct(IHM1 v' H)as[N[EN HN]]end.
     exists(MPi N M2);split;[cbn[erase];now rewrite EN|].
     eapply(walk_map _ _ (fun x=>MPi x M2));[|exact HN];intros k x y H;now apply ms_pi_l.
   + match goal with H:step nat _ (erase M2) ?v'|-_=>
       destruct(IHM2 v' H)as[N[EN HN]]end.
     exists(MPi M1 N);split;[cbn[erase];now rewrite EN|].
     eapply(walk_map _ _ (fun x=>MPi M1 x));[|exact HN];intros k x y H;now apply ms_pi_r.
 - inversion HS.
 - inversion HS;subst.
   + match goal with H:step nat _ (erase M1) ?v'|-_=>
       destruct(IHM1 v' H)as[N[EN HN]]end.
     exists(MLam N M2);split;[cbn[erase];now rewrite EN|].
     eapply(walk_map _ _ (fun x=>MLam x M2));[|exact HN];intros k x y H;now apply ms_lam_l.
   + match goal with H:step nat _ (erase M2) ?v'|-_=>
       destruct(IHM2 v' H)as[N[EN HN]]end.
     exists(MLam M1 N);split;[cbn[erase];now rewrite EN|].
     eapply(walk_map _ _ (fun x=>MLam M1 x));[|exact HN];intros k x y H;now apply ms_lam_r.
 - inversion HS;subst.
   + match goal with H:step nat _ (erase M1) ?v'|-_=>
       destruct(IHM1 v' H)as[N[EN HN]]end.
     exists(MApp N M2);split;[cbn[erase];now rewrite EN|].
     eapply(walk_map _ _ (fun x=>MApp x M2));[|exact HN];intros k x y H;now apply ms_app_l.
   + match goal with H:step nat _ (erase M2) ?v'|-_=>
       destruct(IHM2 v' H)as[N[EN HN]]end.
     exists(MApp M1 N);split;[cbn[erase];now rewrite EN|].
     eapply(walk_map _ _ (fun x=>MApp M1 x));[|exact HN];intros k x y H;now apply ms_app_r.
   + exists(memory_apply M1 M2);split.
     * rewrite erase_apply.
       match goal with E:erase M1=lam _ _|-_=>rewrite E;reflexivity
       |E:lam _ _=erase M1|-_=>rewrite <- E;reflexivity end.
     * apply lambda_apply_walk.
       match goal with E:erase M1=lam _ _|-_=>rewrite E;reflexivity
       |E:lam _ _=erase M1|-_=>rewrite <- E;reflexivity end.
 - destruct(IHM1 v HS)as[N[EN HN]].
   exists(Keep N M2);split;[exact EN|].
   eapply(walk_map _ _ (fun x=>Keep x M2));[|exact HN];intros k x y H;now apply ms_keep_l.
Qed.

Theorem original_walk_lifts n k(t u:Term nat n):@Steps n k t u->
 forall M,erase M=t->exists N,erase N=u /\ memory_walk n k M N.
Proof.
 intro H;induction H as[t|k t u v Hstep Htail IH];intros M EM.
 - exists M;split;[exact EM|constructor].
 - subst t;destruct(original_step_lifts n M u Hstep)as[P[EP HP]].
   destruct(IH P EP)as[N[EN HN]].
   exists N;split;[exact EN|].
   change(memory_walk n(1+k)M N);eapply walk_trans;eassumption.
Qed.

Corollary original_walk_memory_bound n k(t u:Term nat n)M:
 @Steps n k t u->erase M=t->
 exists N,erase N=u /\ memory_nodes M+2*k<=memory_nodes N /\ memory_reduces n M N.
Proof.
 intros H EM;destruct(original_walk_lifts n k t u H M EM)as[N[EN HN]].
 exists N;split;[exact EN|].
 split;[eapply walk_nodes|eapply walk_reduces];eassumption.
Qed.

End PositiveNormalizationMemoryLifting.
Print Assumptions PositiveNormalizationMemoryLifting.original_step_lifts.
Print Assumptions PositiveNormalizationMemoryLifting.original_walk_lifts.
Print Assumptions PositiveNormalizationMemoryLifting.original_walk_memory_bound.

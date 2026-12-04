(** Non-erasing reduction of the external memory syntax. A counted beta step
    strictly increases memory nodes; administrative propagation preserves them.
    This is an external proof device, not a new original PTS reduction rule. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import AbstractRewriting.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory.

Module PositiveNormalizationMemoryReduction.
Import PositiveNormalizationMemory.PositiveNormalizationMemory.

Inductive memory_step n : nat ->memory n ->memory n ->Prop :=
| ms_pi_l k A A' B: memory_step _ k A A' ->memory_step n k(MPi A B)(MPi A' B)
| ms_pi_r k A B B': memory_step _ k B B' ->memory_step n k(MPi A B)(MPi A B')
| ms_lam_l k A A' b: memory_step _ k A A' ->memory_step n k(MLam A b)(MLam A' b)
| ms_lam_r k A b b': memory_step _ k b b' ->memory_step n k(MLam A b)(MLam A b')
| ms_app_l k f f' u: memory_step _ k f f' ->memory_step n k(MApp f u)(MApp f' u)
| ms_app_r k f u u': memory_step _ k u u' ->memory_step n k(MApp f u)(MApp f u')
| ms_keep_l k t t' g: memory_step _ k t t' ->memory_step n k(Keep t g)(Keep t' g)
| ms_keep_r k t g g': memory_step _ k g g' ->memory_step n k(Keep t g)(Keep t g')
| ms_beta A b u:memory_step n 1(MApp(MLam A b)u)
    (Keep(Keep(Keep(memory_subst b u)A)u)(MSort 0))
| ms_admin f g u:memory_step n 0(MApp(Keep f g)u)(Keep(MApp f u)g).
Definition memory_reduction n(t u:memory n):Prop:=exists k,memory_step n k t u.
Definition memory_reduces n:=RTC(memory_reduction n).

Theorem step_nodes n k(t u:memory n):memory_step n k t u ->
 memory_nodes t+2*k<=memory_nodes u.
Proof.
 intro H;induction H;cbn[memory_nodes]in *;try lia.
 pose proof(memory_subst_inflation _ b u);lia.
Qed.
Theorem reduction_nodes n(t u:memory n):memory_reduction n t u ->
 memory_nodes t<=memory_nodes u.
Proof. intros[k H];pose proof(step_nodes _ _ _ _ H);lia. Qed.
Theorem reduces_nodes n(t u:memory n):memory_reduces n t u ->
 memory_nodes t<=memory_nodes u.
Proof. intro H;induction H;[lia|];pose proof(reduction_nodes _ _ _ H);lia. Qed.

Inductive memory_walk n :nat ->memory n ->memory n ->Prop:=
| mw_refl t:memory_walk n 0 t t
| mw_step k l t u v:memory_step n k t u ->memory_walk n l u v ->memory_walk n(k+l)t v.
Theorem walk_nodes n k(t u:memory n):memory_walk n k t u ->
 memory_nodes t+2*k<=memory_nodes u.
Proof. intro H;induction H;[lia|];pose proof(step_nodes _ _ _ _ H);lia. Qed.
Theorem walk_reduces n k(t u:memory n):memory_walk n k t u ->memory_reduces n t u.
Proof. intro H;induction H;[constructor|];eapply rtc_step;[exists k;exact H|exact IHmemory_walk]. Qed.

Lemma reduces_map m n(F:memory m->memory n):
 (forall x y,memory_reduction m x y ->memory_reduction n(F x)(F y))->
 forall x y,memory_reduces m x y ->memory_reduces n(F x)(F y).
Proof. intros HF x y H;induction H;[constructor|];eapply rtc_step;[apply HF;exact H|exact IHRTC]. Qed.

Lemma reduces_pi n A A' B B':memory_reduces n A A' ->memory_reduces(S n)B B' ->
 memory_reduces n(MPi A B)(MPi A' B').
Proof.
 intros HA HB;transitivity(MPi A' B).
 - eapply reduces_map with(F:=fun x=>MPi x B);[|exact HA];intros x y[k H];exists k;now apply ms_pi_l.
 - eapply reduces_map with(F:=fun x=>MPi A' x);[|exact HB];intros x y[k H];exists k;now apply ms_pi_r.
Qed.
Lemma reduces_lam n A A' b b':memory_reduces n A A' ->memory_reduces(S n)b b' ->
 memory_reduces n(MLam A b)(MLam A' b').
Proof.
 intros HA HB;transitivity(MLam A' b).
 - eapply reduces_map with(F:=fun x=>MLam x b);[|exact HA];intros x y[k H];exists k;now apply ms_lam_l.
 - eapply reduces_map with(F:=fun x=>MLam A' x);[|exact HB];intros x y[k H];exists k;now apply ms_lam_r.
Qed.
Lemma reduces_app n f f' u u':memory_reduces n f f' ->memory_reduces n u u' ->
 memory_reduces n(MApp f u)(MApp f' u').
Proof.
 intros HF HU;transitivity(MApp f' u).
 - eapply reduces_map with(F:=fun x=>MApp x u);[|exact HF];intros x y[k H];exists k;now apply ms_app_l.
 - eapply reduces_map with(F:=fun x=>MApp f' x);[|exact HU];intros x y[k H];exists k;now apply ms_app_r.
Qed.
Lemma reduces_keep n t t' g g':memory_reduces n t t' ->memory_reduces n g g' ->
 memory_reduces n(Keep t g)(Keep t' g').
Proof.
 intros HT HG;transitivity(Keep t' g).
 - eapply reduces_map with(F:=fun x=>Keep x g);[|exact HT];intros x y[k H];exists k;now apply ms_keep_l.
 - eapply reduces_map with(F:=fun x=>Keep t' x);[|exact HG];intros x y[k H];exists k;now apply ms_keep_r.
Qed.

Theorem apply_reduces n(f:memory n):forall u,
 memory_reduces n(MApp f u)(memory_apply f u).
Proof.
 induction f;intro u;cbn[memory_apply];try constructor.
 - apply rtc_in;exists 1;constructor.
 - transitivity(Keep(MApp f1 u)f2).
   + apply rtc_in;exists 0;constructor.
   + apply reduces_keep;[apply IHf1|constructor].
Qed.
Theorem pass_reduces n(t:memory n):memory_reduces n t(memory_pass t).
Proof.
 induction t;cbn[memory_pass];try constructor.
 - now apply reduces_pi.
 - now apply reduces_lam.
 - transitivity(MApp(memory_pass t1)(memory_pass t2));[now apply reduces_app|apply apply_reduces].
 - now apply reduces_keep.
Qed.

Lemma normal_step_impossible n k(t u:memory n):memory_normal t=true ->memory_step n k t u ->False.
Proof.
 intros HN HS;induction HS;cbn[memory_normal memory_head_plain]in HN;
 repeat rewrite Bool.andb_true_iff in HN;intuition discriminate.
Qed.
Theorem normal_reduces_equal n(t u:memory n):memory_normal t=true ->memory_reduces n t u ->t=u.
Proof.
 intros HN H;induction H;[reflexivity|].
 destruct H as[k H];exfalso;eapply normal_step_impossible;eassumption.
Qed.

End PositiveNormalizationMemoryReduction.
Print Assumptions PositiveNormalizationMemoryReduction.walk_nodes.
Print Assumptions PositiveNormalizationMemoryReduction.pass_reduces.
Print Assumptions PositiveNormalizationMemoryReduction.normal_reduces_equal.

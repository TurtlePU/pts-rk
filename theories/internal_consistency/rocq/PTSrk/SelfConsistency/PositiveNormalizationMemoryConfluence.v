(** Confluence of the external non-erasing memory calculus. Parallel reduction
    contracts only redexes present at its source; it is separate from the
    bottom-up degree pass used for the quantitative normalization bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import AbstractRewriting.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
 PositiveNormalizationMemorySubstitution PositiveNormalizationMemoryReduction.

Module PositiveNormalizationMemoryConfluence.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
 PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
 PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction.

Inductive parallel n:memory n->memory n->Prop:=
| mp_refl t:parallel n t t
| mp_pi A A' B B':parallel _ A A' ->parallel _ B B' ->parallel n(MPi A B)(MPi A' B')
| mp_lam A A' b b':parallel _ A A' ->parallel _ b b' ->parallel n(MLam A b)(MLam A' b')
| mp_app f f' u u':parallel _ f f' ->parallel _ u u' ->parallel n(MApp f u)(MApp f' u')
| mp_keep t t' g g':parallel _ t t' ->parallel _ g g' ->parallel n(Keep t g)(Keep t' g')
| mp_beta A A' b b' u u':parallel _ A A' ->parallel _ b b' ->parallel _ u u' ->
 parallel n(MApp(MLam A b)u)(Keep(Keep(Keep(memory_subst b' u')A')u')(MSort 0))
| mp_admin f f' g g' u u':parallel _ f f' ->parallel _ g g' ->parallel _ u u' ->
 parallel n(MApp(Keep f g)u)(Keep(MApp f' u')g').

Lemma parallel_rename m(t u:memory m):parallel m t u ->
 forall n(rho:Fin m->Fin n),parallel n(memory_rename rho t)(memory_rename rho u).
Proof.
 intro H;induction H;intros;cbn[memory_rename];try solve[constructor;auto].
 rewrite memory_rename_subst;constructor;auto.
Qed.
Lemma parallel_transpose m n(sigma tau:Fin m->memory n):
 (forall i,parallel n(sigma i)(tau i))->
 forall i,parallel(S n)(memory_transpose sigma i)(memory_transpose tau i).
Proof.
 intros H i;dependent elimination i;cbn[memory_transpose fin_match];
 [constructor|apply parallel_rename,H].
Qed.
Lemma parallel_replacement m(t:memory m):forall n(sigma tau:Fin m->memory n),
 (forall i,parallel n(sigma i)(tau i))->parallel n(memory_replace sigma t)(memory_replace tau t).
Proof.
 induction t;intros n' sigma tau H;cbn[memory_replace].
 - constructor.
 - apply mp_pi;[apply IHt1;exact H|apply IHt2;now apply parallel_transpose].
 - apply H.
 - apply mp_lam;[apply IHt1;exact H|apply IHt2;now apply parallel_transpose].
 - apply mp_app;[apply IHt1;exact H|apply IHt2;exact H].
 - apply mp_keep;[apply IHt1;exact H|apply IHt2;exact H].
Qed.
Lemma parallel_replace m(t u:memory m):parallel m t u ->
 forall n(sigma tau:Fin m->memory n),(forall i,parallel n(sigma i)(tau i))->
 parallel n(memory_replace sigma t)(memory_replace tau u).
Proof.
 intro H;induction H;intros;cbn[memory_replace];
 try solve[apply parallel_replacement;assumption];
 try solve[constructor;eauto using parallel_transpose].
 rewrite memory_replace_subst;constructor;eauto using parallel_transpose.
Qed.
Lemma parallel_subst n(b b':memory(S n))(u u':memory n):
 parallel(S n)b b' ->parallel n u u' ->parallel n(memory_subst b u)(memory_subst b' u').
Proof.
 intros HB HU;unfold memory_subst;apply parallel_replace;[exact HB|].
 intro i;dependent elimination i;cbn[fin_match];[exact HU|constructor].
Qed.

Fixpoint develop {n}(t:memory n):memory n:=
 match t with
 | MSort r=>MSort r|MVar i=>MVar i
 | MPi A B=>MPi(develop A)(develop B)
 | MLam A b=>MLam(develop A)(develop b)
 | Keep t g=>Keep(develop t)(develop g)
 | MApp f u=>match f with
   | MLam A b=>Keep(Keep(Keep(memory_subst(develop b)(develop u))(develop A))(develop u))(MSort 0)
   | Keep f g=>Keep(MApp(develop f)(develop u))(develop g)
   | _=>MApp(develop f)(develop u)end
 end.

Lemma parallel_develop n(t:memory n):parallel n t(develop t).
Proof.
 revert n t;fix IH 2;intros n t;destruct t;cbn[develop];
 try solve[constructor;apply IH|constructor].
 pose proof(IH n t1)as HF;destruct t1;cbn[develop]in *;
 try solve[apply mp_app;[exact HF|apply IH]];constructor;apply IH.
Qed.
Lemma parallel_lam_shape n A b(t:memory n):parallel n(MLam A b)t ->
 exists A' b',t=MLam A' b' /\ parallel n A A' /\ parallel(S n)b b'.
Proof. intro H;inversion H;subst;repeat eexists;auto using mp_refl. Qed.
Lemma parallel_keep_shape n f g(t:memory n):parallel n(Keep f g)t ->
 exists f' g',t=Keep f' g' /\ parallel n f f' /\ parallel n g g'.
Proof. intro H;inversion H;subst;repeat eexists;auto using mp_refl. Qed.

Theorem parallel_triangle n(t u:memory n):parallel n t u ->parallel n u(develop t).
Proof.
 intro H;induction H;cbn[develop];try solve[apply parallel_develop|constructor;assumption].
 - destruct f;cbn[develop]in *;try solve[constructor;assumption].
   + destruct(parallel_lam_shape _ _ _ _ H)as[A1[b1[->[HA HB]]]].
     inversion IHparallel1;subst;constructor;auto using mp_refl.
   + destruct(parallel_keep_shape _ _ _ _ H)as[ff[gg[->[HF HG]]]].
     inversion IHparallel1;subst;constructor;auto using mp_refl.
 - repeat apply mp_keep;auto using mp_refl,parallel_subst.
 - constructor;[constructor;assumption|assumption].
Qed.

Theorem parallel_diamond n:ChurchRosser(parallel n).
Proof.
 intros t u v HU HV;exists(develop t);split;apply parallel_triangle;assumption.
Qed.

Lemma step_parallel n k(t u:memory n):memory_step n k t u ->parallel n t u.
Proof. intro H;induction H;constructor;auto using mp_refl. Qed.
Lemma parallel_reduces n(t u:memory n):parallel n t u ->memory_reduces n t u.
Proof.
 intro H;induction H;try solve[constructor|apply reduces_pi;assumption|
 apply reduces_lam;assumption|apply reduces_app;assumption|apply reduces_keep;assumption].
 - transitivity(MApp(MLam A' b')u').
   + apply reduces_app;[now apply reduces_lam|assumption].
   + apply rtc_in;exists 1;constructor.
 - transitivity(MApp(Keep f' g')u').
   + apply reduces_app;[now apply reduces_keep|assumption].
   + apply rtc_in;exists 0;constructor.
Qed.
Lemma parallel_rtc_equiv n(t u:memory n):RTC(parallel n)t u <->memory_reduces n t u.
Proof.
 split;intro H;induction H;[constructor| |constructor|].
 - eapply rtc_trans;[apply parallel_reduces;exact H|exact IHRTC].
 - destruct H as[k H];eapply rtc_step;[eapply step_parallel;exact H|exact IHRTC].
Qed.
Theorem memory_confluence n:ChurchRosser(memory_reduces n).
Proof.
 apply(proj1(CR_ext(RTC(parallel n))(memory_reduces n)(parallel_rtc_equiv n))).
 apply CR_RTC,parallel_diamond.
Qed.

Theorem normal_form_bounds_reduct n(t v u:memory n):
 memory_reduces n t v ->memory_normal v=true ->memory_reduces n t u ->
 memory_nodes u<=memory_nodes v.
Proof.
 intros HV HN HU;destruct(memory_confluence n t u v HU HV)as[w[HUW HVW]].
 pose proof(normal_reduces_equal n v w HN HVW);subst w;now apply reduces_nodes.
Qed.
Corollary normal_form_bounds_walk n(t v u:memory n)k:
 memory_reduces n t v ->memory_normal v=true ->memory_walk n k t u ->
 2*k+memory_nodes t<=memory_nodes v.
Proof.
 intros HV HN HW;pose proof(walk_nodes _ _ _ _ HW).
 pose proof(normal_form_bounds_reduct n t v u HV HN(walk_reduces _ _ _ _ HW));lia.
Qed.
End PositiveNormalizationMemoryConfluence.
Print Assumptions PositiveNormalizationMemoryConfluence.memory_confluence.
Print Assumptions PositiveNormalizationMemoryConfluence.normal_form_bounds_reduct.
Print Assumptions PositiveNormalizationMemoryConfluence.normal_form_bounds_walk.

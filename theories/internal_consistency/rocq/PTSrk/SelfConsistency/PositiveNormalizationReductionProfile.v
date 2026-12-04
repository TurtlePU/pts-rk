(** Counted chains of the ORIGINAL annotated beta reduction and an independent
    height/node profile. No normalization, typing or certificate bound is built
    into the chain relation. Applications must derive the profile premises. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds.

Module PositiveNormalizationReductionProfile.

Inductive Steps {n} : nat -> Term nat n -> Term nat n -> Prop :=
| steps_zero t : Steps 0 t t
| steps_step k t v u : step nat n t v -> Steps k v u -> Steps(S k)t u.

Definition Profile {n}(t:Term nat n)H M :=
 forall k u,Steps k t u -> k<=H /\ nodes u<=M.

Lemma steps_append n k l(t u v:Term nat n) :
 Steps k t u ->Steps l u v ->Steps(k+l)t v.
Proof. intros H;induction H;intro HL;cbn[Nat.add];[exact HL|econstructor;eauto]. Qed.
Lemma steps_rtc n k(t u:Term nat n) :Steps k t u ->reduces_to nat n t u.
Proof. intro H;induction H;[constructor|econstructor;eauto]. Qed.
Lemma rtc_steps n(t u:Term nat n) :reduces_to nat n t u ->exists k,Steps k t u.
Proof.
 intro H;induction H as[t|t v u HS HR[k HK]].
 - exists 0;constructor.
 - exists(S k);econstructor;eauto.
Qed.
Lemma steps_map m n(f:Term nat m->Term nat n) :
 (forall t u,step nat m t u ->step nat n(f t)(f u)) ->
 forall k t u,Steps k t u ->Steps k(f t)(f u).
Proof. intros HF k t u H;induction H;[constructor|econstructor;eauto]. Qed.

Lemma profile_nodes n(t:Term nat n)H M :Profile t H M ->nodes t<=M.
Proof. intro HP;exact(proj2(HP 0 t(steps_zero t))). Qed.
Lemma profile_mono n(t:Term nat n)H H' M M' :
 H<=H' ->M<=M' ->Profile t H M ->Profile t H' M'.
Proof. intros HH HM HP k u HS;destruct(HP k u HS);split;lia. Qed.
Lemma profile_step_positive n(t u:Term nat n)H M :
 Profile t H M ->step nat n t u ->1<=H.
Proof.
 intros HP HS;pose proof(proj1(HP 1 u(steps_step 0 t u u HS(steps_zero u))));lia.
Qed.
Lemma profile_step n(t u:Term nat n)H M :
 Profile t(S H)M ->step nat n t u ->Profile u H M.
Proof. intros HP HS k v HT;destruct(HP(S k)v(steps_step k t u v HS HT));split;lia. Qed.
Lemma profile_reduct n k(t u:Term nat n)H M :
 Profile t H M ->Steps k t u ->Profile u(H-k)M.
Proof.
 intros HP HS l v HT;destruct(HP(k+l)v(steps_append _ _ _ _ _ _ HS HT));split;lia.
Qed.
Lemma profile_context m n(f:Term nat m->Term nat n)t H M :
 (forall a b,step nat m a b ->step nat n(f a)(f b)) ->
 (forall a,nodes a<=nodes(f a)) ->Profile(f t)H M ->Profile t H M.
Proof.
 intros HF HN HP k u HS;destruct(HP k(f u)(steps_map _ _ f HF _ _ _ HS))as[HK HU].
 split;[exact HK|pose proof(HN u);lia].
Qed.

End PositiveNormalizationReductionProfile.
Print Assumptions PositiveNormalizationReductionProfile.steps_rtc.
Print Assumptions PositiveNormalizationReductionProfile.profile_reduct.
Print Assumptions PositiveNormalizationReductionProfile.profile_context.

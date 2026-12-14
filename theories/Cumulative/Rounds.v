(** The existing bottom-up reducer and its cost model, with the
    existential bound on heads of redexes in the annotated input. *)
From Stdlib Require Import PeanoNat Bool Lia.
From PTSrk.Cumulative Require Export Redexes.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.

Local Existing Instance Full.cumulative.
Local Existing Instance Full.cumulative_total.

(** If a pass exposes a lambda, the application spine that produced it
    was headed by a lambda with an original redex. *)
Lemma exposed {n} (t : Term nat n) : forall G T d,
    wf G -> Full.extended G t T -> bounded G t d ->
    (isLambda t = true -> degree G t d) ->
    isLambda (greedy t) = true -> degree G t d.
Proof.
  induction t; intros G T d w h safe original out; try discriminate out.
  - apply original. reflexivity.
  - destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [hf _]]].
    destruct safe as [bf [_ op]].
    assert (shown : isLambda (greedy t1) = true).
    { cbn [greedy] in out. destruct (greedy t1); try discriminate out; reflexivity. }
    exact (proj2 (application_degree G t1 t2 T d w h (IHt1 G _ d w hf bf op shown))).
Qed.

Lemma descent {n} (t : Term nat n) : forall G T d,
    wf G -> Full.extended G t T -> bounded G t (S d) -> bounded G (greedy t) d.
Proof.
  induction t; intros G T d w h safe; cbn [greedy bounded] in *; try exact I.
  - destruct (Π_inversion Full.cumulative _ _ _ h) as [a [b [? [_ [ha [hb _]]]]]].
    destruct safe. split; [eapply IHt1; eassumption |].
    eapply reduce_domain; [exact w | exact ha | apply greedy_sound |].
    eapply IHt2; [exact (wf_cons _ w ha) | exact hb | assumption].
  - destruct (λ_inversion Full.cumulative _ _ _ h) as [a [B [ha [hb _]]]].
    destruct safe. split; [eapply IHt1; eassumption |].
    eapply reduce_domain; [exact w | exact ha | apply greedy_sound |].
    eapply IHt2; [exact (wf_cons _ w ha) | exact hb | assumption].
  - destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [hf [hu _]]]].
    destruct safe as [bf [bu op]].
    pose proof (IHt1 G (Π A B) d w hf bf) as cf.
    pose proof (IHt2 G A d w hu bu) as cu.
    pose proof (@subject_reduction' nat _ _ Full.cumulative Full.cumulative_total
      _ _ _ hf w (greedy_sound t1)) as tf.
    destruct (greedy t1) as [i | C D | i | C b | v x] eqn:e;
      try (split; [exact cf | split; [exact cu | discriminate]]).
    pose proof (exposed _ G _ _ w hf bf op ltac:(rewrite e; reflexivity)) as df.
    destruct (proj1 (application_degree G t1 t2 T (S d) w h df)) as [a [le du]].
    destruct (λ_inversion Full.cumulative _ _ _ tf) as [c [D [hc [_ same]]]].
    destruct (equiv_Π_inversion _ _ _ _ same) as [ac _].
    eapply beta_bound; [| | exact cu | exact (proj2 cf)].
    + eapply typ_conv; [|exact hc |exact ac].
      eapply subject_reduction'; [exact hu |exact w |apply greedy_sound].
    + eapply degree_reduct; [exact w | |apply greedy_sound].
      destruct du as [L [l [ll rest]]]. exists L, l. split; [lia |exact rest].
Qed.

Lemma zero_normal {n} (t : Term nat n) : forall G T,
    wf G -> Full.extended G t T -> bounded G t 0 -> normalb t = true.
Proof.
  induction t; intros G T w h safe; cbn [bounded normalb] in *; try reflexivity.
  - destruct (Π_inversion Full.cumulative _ _ _ h) as [a [b [? [_ [ha [hb _]]]]]].
    destruct safe. apply andb_true_iff. split; [eapply IHt1; eassumption |].
    eapply IHt2; [exact (wf_cons _ w ha) |exact hb |assumption].
  - destruct (λ_inversion Full.cumulative _ _ _ h) as [a [B [ha [hb _]]]].
    destruct safe. apply andb_true_iff. split; [eapply IHt1; eassumption |].
    eapply IHt2; [exact (wf_cons _ w ha) |exact hb |assumption].
  - destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [hf [hu _]]]].
    destruct safe as [bf [bu op]]. rewrite (IHt1 G _ w hf bf), (IHt2 G _ w hu bu).
    destruct t1; try reflexivity.
    pose proof (lambda_positive _ _ _ _ w (op eq_refl)). lia.
Qed.

Theorem reaches_normal {n} d (G : Ctx nat n) t T :
  wf G -> Full.extended G t T -> bounded G t d -> normalb (rounds d t) = true.
Proof.
  revert t. induction d; intros t w h b; cbn [rounds].
  - exact (zero_normal t G T w h b).
  - apply IHd; [exact w | |exact (descent t G T d w h b)].
    eapply subject_reduction'; [exact h |exact w |apply greedy_sound].
Qed.

Theorem fixed_degree {n} d G (t T : Term nat n) :
  wf G -> Full.extended G t T -> bounded G t d ->
  exists u, fst (normalizeCosted d t) = Some u /\ t ↠ᵝ u /\
    (forall v, ~ u →ᵝ v) /\ Full.extended G u T /\
    snd (normalizeCosted d t) <= tower (2*d+1) (nodes t+5*d+2).
Proof.
  intros w h b. pose proof (reaches_normal d G t T w h b) as nf.
  exists (rounds d t). split.
  - rewrite normalizeCosted_correct. unfold normalizeWithin. now rewrite nf.
  - split; [apply rounds_sound |]. split; [exact (normalb_sound _ nf) |]. split.
    + eapply subject_reduction'; [exact h |exact w |apply rounds_sound].
    + rewrite Nat.add_1_r. apply normalizeCosted_elementary.
Qed.

Print Assumptions fixed_degree.

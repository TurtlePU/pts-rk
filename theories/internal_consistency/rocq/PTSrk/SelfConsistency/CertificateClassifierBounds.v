(** Depth and retained-span bounds for the literal classifier worker.
    These are bounds on the existing raw transformation, not a new checker. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificatePackets CertificateClassifier
  CertificateClassifierErasure CertificateSpanBudget.

Module CertificateClassifierBounds.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificatePackets.CertificatePackets
  CertificateClassifier.CertificateClassifier
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateSpanBudget.CertificateSpanBudget.

Fixpoint height {n} (p : Certificate n) : nat :=
  match p with
  | SortRule _ | VariableRule _ _ => 0
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q | ConversionRule _ _ _ _ p q _ =>
      S (Nat.max (height p) (height q))
  end.

Lemma renamed_height n (p : Certificate n) : forall m f,
  height (@rename_certificate n p m f) = height p.
Proof. induction p; intros; cbn [rename_certificate height];
  rewrite ?IHp1, ?IHp2; reflexivity. Qed.

Lemma lifted_height n m s (qs : Fin n -> Certificate m) A Q :
  (forall i, height (qs i) <= Q) ->
  forall i, height (lift_certificates s qs A i) <= Q.
Proof.
  intros H i; dependent elimination i as [fzero | fsucc j].
  - cbn [lift_certificates fin_match height]; lia.
  - change (height (rename_certificate (qs j) fsucc) <= Q).
    rewrite renamed_height; apply H.
Qed.

Theorem replaced_height n (p : Certificate n) : forall m s qs Q,
  (forall i, height (qs i) <= Q) ->
  height (@replace_certificate n p m s qs) <= height p + Q.
Proof.
  induction p; intros m s qs Q HQ; cbn [replace_certificate height].
  - lia.
  - apply HQ.
  - specialize (IHp1 m s qs Q HQ).
    specialize (IHp2 (S m) (transpose s) (lift_certificates s qs t) Q
      (lifted_height n m s qs t Q HQ)); lia.
  - specialize (IHp1 m s qs Q HQ).
    specialize (IHp2 (S m) (transpose s) (lift_certificates s qs t) Q
      (lifted_height n m s qs t Q HQ)); lia.
  - specialize (IHp1 m s qs Q HQ); specialize (IHp2 m s qs Q HQ); lia.
  - specialize (IHp1 m s qs Q HQ); specialize (IHp2 m s qs Q HQ); lia.
Qed.

Lemma parts_supported n (p : Certificate n) : forall R,
  supported p R -> supported (snd (snd (snd (parts p)))) R.
Proof.
  induction p; intros R HP; cbn [parts supported] in *; try exact I.
  - exact (proj2 HP).
  - destruct HP as [k [HK [HP [HQ HE]]]].
    eapply supported_mono; [apply IHp1; exact HP | lia].
Qed.

Lemma parts_height n (p : Certificate n) :
  height (snd (snd (snd (parts p)))) <= height p.
Proof. induction p; cbn [parts height snd] in *; lia. Qed.

Lemma extend_supported n H a (p : Certificate n) Q :
  supported p Q -> (forall i, supported (snd (H i)) Q) ->
  forall i, supported (snd (extend H a p i)) Q.
Proof.
  intros HP HH i; dependent elimination i as [fzero | fsucc j];
    cbn [extend fin_match snd]; apply renamed_supported; auto.
Qed.

Theorem execute_supported n (p : Certificate n) : forall G H R Q,
  supported p R -> (forall i, supported (snd (H i)) Q) -> R <= Q ->
  supported (snd (execute p G H)) (Q + R * height p).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R Q HP HH HR;
    cbn [execute height]; try exact I.
  - cbn [snd]; replace (Q+R*0) with Q by lia; apply HH.
  - cbn [supported] in HP; destruct HP as [HP HQ].
    pose proof (IHq (G & A) (extend H a p) R Q HQ
      (extend_supported _ _ _ _ _ (supported_mono _ p R Q HP HR) HH) HR) as HB.
    destruct (execute q (G & A) (extend H a p)) as [b P]; cbn [snd] in HB.
    cbn [snd supported]; split; eapply supported_mono; try eassumption;
      pose proof (Nat.le_max_r (height p) (height q)); nia.
  - cbn [supported] in HP; destruct HP as [HP HQ].
    pose proof (parts_supported _ (snd (execute p G H)) _
      (IHp G H R Q HP HH HR)) as HB.
    destruct (parts (snd (execute p G H))) as [a [b [PA PB]]]; cbn [snd] in HB.
    cbn [snd]; eapply supported_mono.
    + apply replaced_supported with (Q := R); [exact HB |].
      intro i; dependent elimination i as [fzero | fsucc j];
        cbn [fin_match supported]; auto.
    + pose proof (Nat.le_max_l (height p) (height q)); nia.
  - cbn [supported] in HP; destruct HP as [k [HK [HP [HQ HE]]]].
    cbn [snd]; eapply supported_mono; [exact HQ | nia].
Qed.

Lemma extend_height n H a (p : Certificate n) E :
  height p <= E -> (forall i, height (snd (H i)) <= E) ->
  forall i, height (snd (extend H a p i)) <= E.
Proof.
  intros HP HH i; dependent elimination i as [fzero | fsucc j];
    cbn [extend fin_match snd]; rewrite renamed_height; auto.
Qed.

Theorem execute_height n (p : Certificate n) : forall G H E,
  height p <= E -> (forall i, height (snd (H i)) <= E) ->
  height (snd (execute p G H)) <= E + height p * height p.
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H E HP HH;
    cbn [height] in HP; cbn [execute height].
  - cbn [snd height]; lia.
  - cbn [snd]; specialize (HH i); nia.
  - cbn [snd height]; lia.
  - assert (Hq : height q <= E) by lia.
    assert (Hp : height p <= E) by lia.
    pose proof (IHq (G & A) (extend H a p) E Hq (extend_height _ _ _ _ _ Hp HH)) as HB.
    destruct (execute q (G & A) (extend H a p)) as [b P]; cbn [snd] in HB.
    cbn [snd height]; nia.
  - assert (Hp : height p <= E) by lia.
    pose proof (IHp G H E Hp HH) as HB.
    pose proof (parts_height _ (snd (execute p G H))) as HC.
    destruct (parts (snd (execute p G H))) as [a [b [PA PB]]]; cbn [snd] in HC.
    cbn [snd]; eapply Nat.le_trans.
    + apply replaced_height with (Q := height q).
      intro i; dependent elimination i as [fzero | fsucc j]; cbn [fin_match height]; lia.
    + nia.
  - cbn [snd]; nia.
Qed.

Corollary reconstruct_supported n (p : Certificate n) G H HC R Q :
  supported p R -> (forall i, supported (snd (environment H i)) Q) -> R <= Q ->
  supported (snd (output (reconstruct p G H HC))) (Q + R * height p).
Proof. rewrite reconstruct_erases; apply execute_supported. Qed.

Corollary reconstruct_height n (p : Certificate n) G H HC E :
  height p <= E -> (forall i, height (snd (environment H i)) <= E) ->
  height (snd (output (reconstruct p G H HC))) <= E + height p * height p.
Proof. rewrite reconstruct_erases; apply execute_height. Qed.

End CertificateClassifierBounds.
Print Assumptions CertificateClassifierBounds.replaced_height.
Print Assumptions CertificateClassifierBounds.execute_supported.
Print Assumptions CertificateClassifierBounds.execute_height.
Print Assumptions CertificateClassifierBounds.reconstruct_supported.
Print Assumptions CertificateClassifierBounds.reconstruct_height.

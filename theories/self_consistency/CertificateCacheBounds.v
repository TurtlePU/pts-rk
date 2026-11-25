(** Initialization costs of the proof-only hereditary cache. Subsequent
    cached classifier calls use a retained field, with no reconstruction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateClassifierErasure
  CertificateClassifierBounds CertificateSpanBudget CertificateParallelSpans CertificateHereditaryCache.

Module CertificateCacheBounds.
Import NativeProofCodes.NativeProofCodes CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelSpans.CertificateParallelSpans CertificateHereditaryCache.CertificateHereditaryCache.

Lemma stamp_supported n (p : Certificate n) c R :
  supported p R -> supported (snd c) R -> supported (stamp p c) R.
Proof.
  intros HP HC; cbn [stamp supported]; exists 0.
  rewrite Nat.sub_0_r; repeat split; try assumption; try lia; apply span_reflexive.
Qed.

Theorem decorated_supported n (p : Certificate n) : forall G H R Q,
  supported p R -> (forall i, supported (snd (H i)) Q) -> R <= Q ->
  supported (decorate p G H) (Q+R*height p).
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R Q HP HH HR.
  all: match goal with |- supported (decorate ?p _ _) _ =>
    pose proof (execute_supported _ p G H R Q HP HH HR) as HC end.
  all: cbn [decorate]; apply stamp_supported; [|exact HC].
  all: cbn [supported height] in HP |- *; try exact I.
  - destruct HP as [HP HQ]; split; eapply supported_mono.
    + apply IHp; eassumption.
    + nia.
    + apply IHq; [exact HQ | | exact HR].
      apply extend_supported; [eapply supported_mono; [exact HP | exact HR] | exact HH].
    + nia.
  - destruct HP as [HP HQ]; split; eapply supported_mono.
    + apply IHp; eassumption.
    + nia.
    + apply IHq; [exact HQ | | exact HR].
      apply extend_supported; [eapply supported_mono; [exact HP | exact HR] | exact HH].
    + nia.
  - destruct HP as [HP HQ]; split; eapply supported_mono.
    + apply IHp; eassumption.
    + nia.
    + apply IHq; eassumption.
    + nia.
  - destruct HP as [k [HK [HP [HQ HE]]]]; exists k; split; [nia | split].
    + eapply supported_mono; [apply IHp; [exact HP | exact HH | lia] |]; nia.
    + split; [eapply supported_mono; [exact HQ | nia] | exact HE].
Qed.

Lemma stamp_height n (p : Certificate n) c :
  height (stamp p c) = S (Nat.max (height p) (height (snd c))).
Proof. reflexivity. Qed.

Definition cache_height E h := E+h*h+2*h+1.

Theorem decorated_height n (p : Certificate n) : forall G H E,
  height p <= E -> (forall i, height (snd (H i)) <= E) ->
  height (decorate p G H) <= cache_height E (height p).
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H E HP HH.
  all: match goal with |- height (decorate ?p _ _) <= _ =>
    pose proof (execute_height _ p G H E HP HH) as HC end.
  all: cbn [decorate]; rewrite stamp_height.
  all: cbn [height] in HP,HC |- *; unfold cache_height.
  - nia.
  - cbn [execute] in HC; nia.
  - specialize (IHp G H E ltac:(lia) HH).
    specialize (IHq (G & A) (extend H a p) E ltac:(lia)
      (extend_height n H a p E ltac:(lia) HH)).
    unfold cache_height in IHp,IHq; nia.
  - specialize (IHp G H E ltac:(lia) HH).
    specialize (IHq (G & A) (extend H a p) E ltac:(lia)
      (extend_height n H a p E ltac:(lia) HH)).
    unfold cache_height in IHp,IHq; nia.
  - specialize (IHp G H E ltac:(lia) HH); specialize (IHq G H E ltac:(lia) HH).
    unfold cache_height in IHp,IHq; nia.
  - specialize (IHp G H E ltac:(lia) HH); unfold cache_height in IHp.
    cbn [execute snd] in HC |- *; nia.
Qed.

End CertificateCacheBounds.
Print Assumptions CertificateCacheBounds.decorated_supported.
Print Assumptions CertificateCacheBounds.decorated_height.

(** Explicit size bounds for the conversion trees constructed by the compiler.
    The substitution estimate charges every copied congruence context. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateEqualityOperations CertificateMass.

Module CertificateEqualityMass.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateEqualityOperations.CertificateEqualityOperations CertificateMass.CertificateMass.

Lemma lift_mass n (e : EqualityCode n) m F S C :
  (forall t, nodes (F t) <= nodes t + C) ->
  (forall p, step_mass (S p) <= step_mass p + C) ->
  equality_mass (@lift_equality n m F S e) <= (C+1)*equality_mass e.
Proof.
  intros HF HS; induction e; cbn [lift_equality equality_mass].
  - specialize (HF t); nia.
  - specialize (HS s); nia.
  - nia.
  - nia.
Qed.

Lemma product_mass n (e : EqualityCode n) f N :
  nodes (equality_source f) <= N -> nodes (equality_target e) <= N ->
  equality_mass (eq_product e f) <= 1 + (N+2)*(equality_mass e+equality_mass f).
Proof.
  intros HF HE; unfold eq_product; cbn [equality_mass].
  pose proof (lift_mass _ e _ (fun A => Π A (equality_source f))
    (fun p => PiLeft p (equality_source f)) (N+1)
    ltac:(intro t; cbn [nodes]; lia) ltac:(intro p; cbn [step_mass]; lia)).
  pose proof (lift_mass _ f _ (Π (equality_target e))
    (PiRight (equality_target e)) (N+1)
    ltac:(intro t; cbn [nodes]; lia) ltac:(intro p; cbn [step_mass]; lia)).
  unfold Rank.RankEstimate.Syn in *; nia.
Qed.
Lemma lambda_mass n (e : EqualityCode n) f N :
  nodes (equality_source f) <= N -> nodes (equality_target e) <= N ->
  equality_mass (eq_lambda e f) <= 1 + (N+2)*(equality_mass e+equality_mass f).
Proof.
  intros HF HE; unfold eq_lambda; cbn [equality_mass].
  pose proof (lift_mass _ e _ (fun A => lam A (equality_source f))
    (fun p => LamLeft p (equality_source f)) (N+1)
    ltac:(intro t; cbn [nodes]; lia) ltac:(intro p; cbn [step_mass]; lia)).
  pose proof (lift_mass _ f _ (lam (equality_target e))
    (LamRight (equality_target e)) (N+1)
    ltac:(intro t; cbn [nodes]; lia) ltac:(intro p; cbn [step_mass]; lia)).
  unfold Rank.RankEstimate.Syn in *; nia.
Qed.
Lemma application_mass n (e f : EqualityCode n) N :
  nodes (equality_source f) <= N -> nodes (equality_target e) <= N ->
  equality_mass (eq_application e f) <= 1 + (N+2)*(equality_mass e+equality_mass f).
Proof.
  intros HF HE; unfold eq_application; cbn [equality_mass].
  pose proof (lift_mass _ e _ (fun t => app t (equality_source f))
    (fun p => AppLeft p (equality_source f)) (N+1)
    ltac:(intro t; cbn [nodes]; lia) ltac:(intro p; cbn [step_mass]; lia)).
  pose proof (lift_mass _ f _ (app (equality_target e))
    (AppRight (equality_target e)) (N+1)
    ltac:(intro t; cbn [nodes]; lia) ltac:(intro p; cbn [step_mass]; lia)).
  unfold Rank.RankEstimate.Syn in *; nia.
Qed.

Lemma powers_join C a b : 2 <= C -> 1 <= a -> 1 <= b ->
  C^a + C^b <= C^(a+b).
Proof.
  intros HC HA HB.
  assert (HA' : 2 <= C^a).
  { eapply Nat.le_trans; [exact HC|rewrite <- (Nat.pow_1_r C) at 1; apply Nat.pow_le_mono_r; lia]. }
  assert (HB' : 2 <= C^b).
  { eapply Nat.le_trans; [exact HC|rewrite <- (Nat.pow_1_r C) at 1; apply Nat.pow_le_mono_r; lia]. }
  rewrite Nat.pow_add_r; nia.
Qed.
Lemma power_positive C k : 1 <= C -> 1 <= C^k.
Proof. intro H; induction k; cbn [Nat.pow]; nia. Qed.

Lemma replacement_join N K Q a b x y :
  2 <= Q -> 1 <= a -> 1 <= b ->
  x <= Q*(N*K+3)^a -> y <= Q*(N*K+3)^b ->
  1+(N*K+2)*(x+y) <= Q*(N*K+3)^(S(a+b)).
Proof.
  intros HQ HA HB HX HY; set (C := N*K+3) in *.
  pose proof (powers_join C a b ltac:(unfold C;lia) HA HB).
  assert (HXY : x+y <= Q*C^(a+b)) by nia.
  pose proof (power_positive C (a+b) ltac:(unfold C;lia)).
  change (1+(N*K+2)*(x+y) <= Q*(C*C^(a+b))). unfold C in *; nia.
Qed.

Theorem replacements_mass n (t : Term nat n) : forall m es s r N K Q,
  nodes t <= N -> 1 <= K -> 2 <= Q ->
  (forall i, witnessed (es i) (s i) (r i)) ->
  (forall i, nodes (s i) <= K) -> (forall i, nodes (r i) <= K) ->
  (forall i, equality_mass (es i) <= Q) ->
  equality_mass (@equal_replacements n t m es) <= Q*(N*K+3)^(nodes t).
Proof.
  induction t; intros m es s r N K Q HN HK HQ HE HS HR HM.
  1: (cbn [equal_replacements equality_mass nodes Nat.pow]; nia).
  2: (cbn [equal_replacements nodes]; specialize (HM f); pose proof (power_positive (N*K+3) 1 ltac:(lia)); nia).
  all: assert (HL : forall i, equality_mass (lift_equalities es i) <= Q).
  all: try (intro i; dependent elimination i as [fzero|fsucc j];
    [change (2 <= Q); exact HQ|change (equality_mass (rename_equality (es j) fsucc) <= Q);
     rewrite equality_rename_mass; apply HM]).
  all: pose proof (equal_replacements_witnessed _ t1 _ es s r HE) as H1.
  all: try pose proof (equal_replacements_witnessed _ t2 _ (lift_equalities es)
    (transpose s) (transpose r) (lifted_equalities_witnessed _ _ es s r HE)) as H2.
  all: try pose proof (equal_replacements_witnessed _ t2 _ es s r HE) as H2.
  all: specialize (IHt1 m es s r N K Q ltac:(cbn [nodes] in HN;lia) HK HQ HE HS HR HM).
  all: try specialize (IHt2 (S m) (lift_equalities es) (transpose s) (transpose r) N K Q
    ltac:(cbn [nodes] in HN;lia) HK HQ (lifted_equalities_witnessed _ _ es s r HE)
    (transpose_nodes _ _ _ _ HK HS) (transpose_nodes _ _ _ _ HK HR) HL).
  all: try specialize (IHt2 m es s r N K Q ltac:(cbn [nodes] in HN;lia) HK HQ HE HS HR HM).
  all: destruct H1 as [_ [E1 F1]], H2 as [_ [E2 F2]].
  all: assert (HP1 : nodes (equality_target (equal_replacements t1 es)) <= N*K).
  all: try (rewrite F1; eapply Nat.le_trans; [apply nodes_replace; eassumption|apply Nat.mul_le_mono_r;cbn [nodes] in HN;lia]).
  all: cbn [equal_replacements nodes].
  all: eapply Nat.le_trans; [first [apply product_mass with (N:=N*K)|
    apply lambda_mass with (N:=N*K)|apply application_mass with (N:=N*K)];
    [rewrite E2; eapply Nat.le_trans; [apply nodes_replace; eauto using transpose_nodes|apply Nat.mul_le_mono_r;cbn [nodes] in HN;lia]|exact HP1]|].
  all: apply replacement_join; auto using nodes_positive.
Qed.

End CertificateEqualityMass.
Print Assumptions CertificateEqualityMass.product_mass.
Print Assumptions CertificateEqualityMass.replacements_mass.

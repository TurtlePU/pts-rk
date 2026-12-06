(** Quantitative Church--Rosser witnesses for the ORIGINAL annotated syntax.
    The input is a checked, possibly untyped conversion certificate. No
    normalization or typing premise is used. Counts measure parallel steps,
    not sequential beta steps or machine time. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes.

Module CertificateConversionBounds.
Import NativeProofCodes.NativeProofCodes.

Inductive path {n} : nat -> Term nat n -> Term nat n -> Prop :=
| path_zero t : path 0 t t
| path_next k t u v : par_step nat n t u -> path k u v -> path (S k) t v.

Lemma path_append n a (t u : Term nat n) : path a t u ->
  forall b v, path b u v -> path (a+b) t v.
Proof.
  intro H; induction H; intros b z K; cbn [Nat.add];
    [exact K | econstructor; eauto].
Qed.

Lemma strip n k (t v : Term nat n) : path k t v ->
  forall u, par_step nat n t u ->
  exists w, path k u w /\ par_step nat n v w.
Proof.
  intro H; induction H; intros z Htz.
  - exists z; split; [constructor | exact Htz].
  - destruct (Confluence.par_step_diamond _ _ _ H Htz) as [q [Huq Hzq]].
    destruct (IHpath q Huq) as [w [Hqw Hvw]].
    exists w; split; [econstructor; eauto | exact Hvw].
Qed.

Theorem rectangle n a (t u : Term nat n) : path a t u ->
  forall b v, path b t v -> exists w, path b u w /\ path a v w.
Proof.
  intro H; induction H; intros b z Htz.
  - exists z; split; [exact Htz | constructor].
  - destruct (strip _ _ _ _ Htz _ H) as [q [Huq Hzq]].
    destruct (IHpath _ _ Huq) as [w [Hvw Hqw]].
    exists w; split; [exact Hvw | econstructor; eauto].
Qed.

Lemma le_power_two k : k <= 2^k.
Proof. induction k; [cbn; lia |].
  rewrite Nat.pow_succ_r' by lia; pose proof (Nat.pow_nonzero 2 k ltac:(lia)); nia. Qed.

Theorem parallel_nodes n (t u : Term nat n) :
  par_step nat n t u -> nodes u <= 2^(nodes t).
Proof.
  intro H; induction H; cbn [nodes].
  - apply le_power_two.
  - pose proof (exponential_join _ _ (nodes_positive T) (nodes_positive U)); lia.
  - pose proof (exponential_join _ _ (nodes_positive T) (nodes_positive t)); lia.
  - pose proof (exponential_join _ _ (nodes_positive f) (nodes_positive t)); lia.
  - eapply Nat.le_trans; [apply nodes_subst |].
    eapply Nat.le_trans; [apply Nat.mul_le_mono; eassumption |].
    rewrite <- Nat.pow_add_r; apply Nat.pow_le_mono_r; lia.
Qed.

Lemma tower_step k x : tower k (2^x) = tower (S k) x.
Proof. induction k; cbn [tower]; [reflexivity | now rewrite IHk]. Qed.

Theorem path_nodes n k (t u : Term nat n) :
  path k t u -> nodes u <= tower k (nodes t).
Proof.
  intro H; induction H; [cbn [tower]; lia |].
  eapply Nat.le_trans; [exact IHpath |].
  rewrite <- tower_step; apply tower_monotone, parallel_nodes, H.
Qed.

(** Each Reduce leaf contributes one parallel step, independently of its
    location depth. Symmetry costs no extra round. *)
Fixpoint rounds {n} (e : EqualityCode n) : nat :=
  match e with
  | Refl _ => 0 | Reduce _ => 1 | Symmetry e => rounds e
  | Transitivity e f => rounds e + rounds f
  end.

Lemma instruction_parallel n (p : StepCode n) :
  par_step nat n (step_source p) (step_target p).
Proof.
  induction p; cbn [step_source step_target];
    eauto using par_step_refl, par_step_pi, par_step_lam,
      par_step_app, par_step_beta.
Qed.

Theorem checked_join n (e : EqualityCode n) : equality_check e = true ->
  exists u, path (rounds e) (equality_source e) u /\
            path (rounds e) (equality_target e) u.
Proof.
  induction e as [t | p | e IH | e IH f JH]; intro HC;
    cbn [rounds equality_source equality_target].
  - exists t; split; constructor.
  - exists (step_target p); split.
    + eapply path_next; [apply instruction_parallel | constructor].
    + eapply path_next; [apply par_step_refl | constructor].
  - destruct (IH HC) as [u [HS HT]]; exists u; split; assumption.
  - cbn [equality_check] in HC; repeat rewrite andb_true_iff in HC.
    destruct HC as [[HE HF] EM]; apply term_eqb_correct in EM.
    destruct (IH HE) as [u [HS HU]], (JH HF) as [v [HV HT]].
    rewrite <- EM in HV.
    destruct (rectangle _ _ _ _ HU _ _ HV) as [w [HUW HVW]].
    exists w; split.
    + eapply path_append; eassumption.
    + rewrite Nat.add_comm; eapply path_append; eassumption.
Qed.

Theorem checked_join_bound n (e : EqualityCode n) : equality_check e = true ->
  exists u, path (rounds e) (equality_source e) u /\
    path (rounds e) (equality_target e) u /\
    nodes u <= tower (rounds e) (nodes (equality_source e)) /\
    nodes u <= tower (rounds e) (nodes (equality_target e)).
Proof.
  intro H; destruct (checked_join _ e H) as [u [HS HT]].
  exists u; repeat split; eauto using path_nodes.
Qed.

Lemma sort_parallel n a (u : Term nat n) :
  par_step nat n (𝓤 a) u -> u = 𝓤 a.
Proof. intro H; dependent elimination H; reflexivity. Qed.

Lemma sort_path n k a (u : Term nat n) : path k (𝓤 a) u -> u = 𝓤 a.
Proof.
  intro H; remember (𝓤 a) as t eqn:E in H; revert E; induction H; intro E; [exact E |].
  subst t; apply sort_parallel in H; subst u; apply IHpath; reflexivity.
Qed.

Theorem checked_sort_rigid n (e : EqualityCode n) a b :
  equality_check e = true -> equality_source e = 𝓤 a ->
  equality_target e = 𝓤 b -> a = b.
Proof.
  intros HC ES ET; destruct (checked_join _ e HC) as [u [HS HT]].
  rewrite ES in HS; rewrite ET in HT.
  apply sort_path in HS, HT; congruence.
Qed.

Lemma product_parallel n A B (u : Term nat n) :
  par_step nat n (Π A B) u ->
  exists A' B', u = Π A' B' /\ par_step nat n A A' /\
    par_step nat (S n) B B'.
Proof.
  intro H; dependent elimination H.
  - exists A, B; split; [reflexivity | split; constructor].
  - exists T', U'; split; [reflexivity | split; assumption].
Qed.

Lemma product_path n k A B (u : Term nat n) : path k (Π A B) u ->
  exists A' B', u = Π A' B' /\ path k A A' /\ path k B B'.
Proof.
  intro H; remember (Π A B) as t eqn:E in H.
  revert A B E; induction H; intros A B E.
  - subst t; exists A, B; split; [reflexivity | split; constructor].
  - subst t; destruct (product_parallel _ _ _ _ H) as [C [D [EU [HA HB]]]].
    destruct (IHpath C D EU) as [C' [D' [EV [HC HD]]]].
    exists C', D'; split; [exact EV | split; econstructor; eauto].
Qed.

Theorem checked_product_join n (e : EqualityCode n) A A' B B' :
  equality_check e = true -> equality_source e = Π A B ->
  equality_target e = Π A' B' ->
  exists C D, path (rounds e) A C /\ path (rounds e) A' C /\
    path (rounds e) B D /\ path (rounds e) B' D /\
    nodes C <= tower (rounds e) (nodes A) /\
    nodes D <= tower (rounds e) (nodes B).
Proof.
  intros HC ES ET; destruct (checked_join _ e HC) as [u [HS HT]].
  rewrite ES in HS; rewrite ET in HT.
  destruct (product_path _ _ _ _ _ HS) as [C [D [EU [HA HB]]]].
  destruct (product_path _ _ _ _ _ HT) as [C' [D' [EU' [HA' HB']]]].
  rewrite EU in EU'; injection EU' as EC ED; subst C' D'.
  exists C, D; repeat split; eauto using path_nodes.
Qed.

End CertificateConversionBounds.
Print Assumptions CertificateConversionBounds.checked_join_bound.
Print Assumptions CertificateConversionBounds.checked_sort_rigid.
Print Assumptions CertificateConversionBounds.checked_product_join.

(** Literal rank values in the concrete certificate operations. These
    bounds are independent of the number of copies made by substitution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations.
Import ListNotations.

Module CertificateRankBounds.
Import RankEstimate NativeProofCodes.NativeProofCodes
  CertificateRenaming.CertificateRenaming CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations.

Definition maximum := fold_right Nat.max 0.
Fixpoint step_rank {n} (p : StepCode n) : nat :=
  match p with
  | Contract A t u => maximum [maxRankLiteral A;maxRankLiteral t;maxRankLiteral u]
  | PiLeft p B | LamLeft p B | AppLeft p B => Nat.max (step_rank p) (maxRankLiteral B)
  | PiRight A p | LamRight A p | AppRight A p => Nat.max (maxRankLiteral A) (step_rank p)
  end.
Fixpoint equality_rank {n} (e : EqualityCode n) : nat :=
  match e with
  | Refl t => maxRankLiteral t | Reduce p => step_rank p | Symmetry e => equality_rank e
  | Transitivity e f => Nat.max (equality_rank e) (equality_rank f)
  end.
Fixpoint certificate_rank {n} (p : Certificate n) : nat :=
  match p with
  | SortRule a => a
  | VariableRule i A => maxRankLiteral A
  | ProductRule A B a b p q => maximum [maxRankLiteral A;maxRankLiteral B;a;b;certificate_rank p;certificate_rank q]
  | AbstractionRule A t B a p q => maximum [maxRankLiteral A;maxRankLiteral t;maxRankLiteral B;a;certificate_rank p;certificate_rank q]
  | ApplicationRule t u A B p q => maximum [maxRankLiteral t;maxRankLiteral u;maxRankLiteral A;maxRankLiteral B;certificate_rank p;certificate_rank q]
  | ConversionRule t A B a p q e => maximum [maxRankLiteral t;maxRankLiteral A;maxRankLiteral B;a;certificate_rank p;certificate_rank q;equality_rank e]
  end.
Fixpoint context_rank {n} (G : Ctx nat n) : nat :=
  match G with ε => 0 | G & A => Nat.max (context_rank G) (maxRankLiteral A) end.

Lemma step_rename_rank n (p : StepCode n) : forall m f,
  step_rank (@rename_step n p m f) = step_rank p.
Proof.
  induction p; intros; cbn [rename_step step_rank maximum fold_right];
    rewrite ?literal_rename, ?IHp; reflexivity.
Qed.
Lemma equality_rename_rank n (p : EqualityCode n) : forall m f,
  equality_rank (@rename_equality n p m f) = equality_rank p.
Proof.
  induction p; intros; cbn [rename_equality equality_rank];
    rewrite ?literal_rename, ?step_rename_rank, ?IHp, ?IHp1, ?IHp2; reflexivity.
Qed.
Lemma certificate_rename_rank n (p : Certificate n) : forall m f,
  certificate_rank (@rename_certificate n p m f) = certificate_rank p.
Proof.
  induction p; intros; cbn [rename_certificate certificate_rank maximum fold_right];
    rewrite ?literal_rename, ?equality_rename_rank, ?IHp1, ?IHp2; reflexivity.
Qed.

Lemma transpose_rank n m (s : Fin n -> Term nat m) R :
  (forall i, maxRankLiteral (s i) <= R) ->
  forall i, maxRankLiteral (transpose s i) <= R.
Proof.
  intros H i; dependent elimination i as [fzero|fsucc j]; [cbn;lia|].
  change (maxRankLiteral (rename fsucc (s j)) <= R); rewrite literal_rename; apply H.
Qed.

Lemma step_replace_rank n (p : StepCode n) : forall m s R,
  step_rank p <= R -> (forall i, maxRankLiteral (s i) <= R) ->
  step_rank (@replace_step n p m s) <= R.
Proof.
  induction p; intros m s R HP HS; cbn [replace_step step_rank maximum fold_right] in *;
    repeat apply Nat.max_lub; try lia;
    eauto using literal_replace, transpose_rank.
  all: first [eapply literal_replace|eapply IHp]; [lia|auto using transpose_rank].
Qed.
Lemma equality_replace_rank n (p : EqualityCode n) : forall m s R,
  equality_rank p <= R -> (forall i, maxRankLiteral (s i) <= R) ->
  equality_rank (@replace_equality n p m s) <= R.
Proof.
  induction p as [t|p|p IHp|p IHp1 q IHp2]; intros m s R HP HS; cbn [replace_equality equality_rank] in *;
    repeat apply Nat.max_lub; try lia;
    eauto using literal_replace, step_replace_rank.
  all: first [eapply literal_replace|eapply step_replace_rank|eapply IHp|eapply IHp1|eapply IHp2];
    [lia|assumption].
Qed.

Lemma lift_certificate_ranks n m (s : Fin n -> Term nat m) qs A R :
  (forall i, maxRankLiteral (s i) <= R) ->
  (forall i, certificate_rank (qs i) <= R) -> maxRankLiteral A <= R ->
  forall i, certificate_rank (lift_certificates s qs A i) <= R.
Proof.
  intros HS HQ HA i; dependent elimination i as [fzero|fsucc j].
  - change (maxRankLiteral (shift (replace s A)) <= R).
    unfold shift; rewrite literal_rename; apply literal_replace; assumption.
  - change (certificate_rank (rename_certificate (qs j) fsucc) <= R).
    rewrite certificate_rename_rank; apply HQ.
Qed.
Theorem certificate_replace_rank n (p : Certificate n) : forall m s qs R,
  certificate_rank p <= R -> (forall i, maxRankLiteral (s i) <= R) ->
  (forall i, certificate_rank (qs i) <= R) ->
  certificate_rank (@replace_certificate n p m s qs) <= R.
Proof.
  induction p; intros m s qs R HP HS HQ;
    cbn [replace_certificate certificate_rank maximum fold_right] in *;
    repeat apply Nat.max_lub; try lia;
    eauto using literal_replace, transpose_rank, lift_certificate_ranks, equality_replace_rank.
  all: first [eapply literal_replace|eapply equality_replace_rank|eapply IHp1|eapply IHp2];
    try lia; auto using transpose_rank.
  all: apply lift_certificate_ranks; try assumption; lia.
Qed.

Lemma step_endpoint_ranks n (p : StepCode n) :
  maxRankLiteral (step_source p) <= step_rank p /\
  maxRankLiteral (step_target p) <= step_rank p.
Proof.
  induction p; cbn [step_source step_target step_rank maximum fold_right maxRankLiteral];
    try destruct IHp; try (split;lia).
  match goal with |- context [subst ?t ?u] => pose proof (literal_subst t u) end; split;lia.
Qed.
Lemma equality_endpoint_ranks n (p : EqualityCode n) :
  maxRankLiteral (equality_source p) <= equality_rank p /\
  maxRankLiteral (equality_target p) <= equality_rank p.
Proof.
  induction p; cbn [equality_source equality_target equality_rank];
    try destruct IHp; try destruct IHp1; try destruct IHp2; try (split;lia).
  apply step_endpoint_ranks.
Qed.
Lemma lift_equality_rank n (e : EqualityCode n) m F S R :
  equality_rank e <= R ->
  (forall t, maxRankLiteral t <= R -> maxRankLiteral (F t) <= R) ->
  (forall p, step_rank p <= R -> step_rank (S p) <= R) ->
  equality_rank (@lift_equality n m F S e) <= R.
Proof.
  intros HE HF HS; induction e; cbn [lift_equality equality_rank] in *;
    repeat apply Nat.max_lub; eauto; lia.
Qed.

Lemma product_equality_rank n (e : EqualityCode n) f R :
  equality_rank e <= R -> equality_rank f <= R -> equality_rank (eq_product e f) <= R.
Proof.
  intros HE HF; pose proof (equality_endpoint_ranks _ e) as [ES ET];
    pose proof (equality_endpoint_ranks _ f) as [FS FT].
  unfold eq_product; cbn [equality_rank]; apply Nat.max_lub;
    apply lift_equality_rank; try assumption;
    intros; cbn [maxRankLiteral step_rank];lia.
Qed.
Lemma lambda_equality_rank n (e : EqualityCode n) f R :
  equality_rank e <= R -> equality_rank f <= R -> equality_rank (eq_lambda e f) <= R.
Proof.
  intros HE HF; pose proof (equality_endpoint_ranks _ e) as [ES ET];
    pose proof (equality_endpoint_ranks _ f) as [FS FT].
  unfold eq_lambda; cbn [equality_rank]; apply Nat.max_lub;
    apply lift_equality_rank; try assumption;
    intros; cbn [maxRankLiteral step_rank];lia.
Qed.
Lemma application_equality_rank n (e f : EqualityCode n) R :
  equality_rank e <= R -> equality_rank f <= R -> equality_rank (eq_application e f) <= R.
Proof.
  intros HE HF; pose proof (equality_endpoint_ranks _ e) as [ES ET];
    pose proof (equality_endpoint_ranks _ f) as [FS FT].
  unfold eq_application; cbn [equality_rank]; apply Nat.max_lub;
    apply lift_equality_rank; try assumption;
    intros; cbn [maxRankLiteral step_rank];lia.
Qed.
Lemma lift_equalities_rank n m (es : Fin n -> EqualityCode m) R :
  (forall i, equality_rank (es i) <= R) ->
  forall i, equality_rank (lift_equalities es i) <= R.
Proof.
  intros H i; dependent elimination i as [fzero|fsucc j]; [cbn;lia|].
  change (equality_rank (rename_equality (es j) fsucc) <= R).
  rewrite equality_rename_rank; apply H.
Qed.
Theorem replacements_equality_rank n (t : Term nat n) : forall m es R,
  maxRankLiteral t <= R -> (forall i, equality_rank (es i) <= R) ->
  equality_rank (@equal_replacements n t m es) <= R.
Proof.
  induction t; intros m es R HT HE; cbn [equal_replacements maxRankLiteral equality_rank] in *;
    try assumption; try apply HE.
  all: first [apply product_equality_rank|apply lambda_equality_rank|apply application_equality_rank].
  all: first [apply IHt1|apply IHt2]; try lia; auto using lift_equalities_rank.
Qed.
Corollary substitution_equality_rank n (t : Term nat (S n)) e R :
  maxRankLiteral t <= R -> equality_rank e <= R -> equality_rank (equal_substitution t e) <= R.
Proof.
  intros HT HE; apply replacements_equality_rank; [exact HT|].
  intro i; dependent elimination i as [fzero|fsucc j];cbn [fin_match equality_rank maxRankLiteral];lia.
Qed.

Lemma lookup_rank n (G : Ctx nat n) i : maxRankLiteral (G !! i) <= context_rank G.
Proof.
  induction G; [dependent elimination i|]; dependent elimination i as [fzero|fsucc j].
  - change (maxRankLiteral (shift t) <= Nat.max (context_rank G) (maxRankLiteral t)).
    unfold shift;rewrite literal_rename;lia.
  - change (maxRankLiteral (shift (G !! j)) <= Nat.max (context_rank G) (maxRankLiteral t)).
    unfold shift;rewrite literal_rename;pose proof (IHG j);lia.
Qed.

End CertificateRankBounds.
Print Assumptions CertificateRankBounds.certificate_replace_rank.
Print Assumptions CertificateRankBounds.substitution_equality_rank.

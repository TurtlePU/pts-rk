(** Counted common reducts as auxiliary evidence for ORIGINAL conversion.
    Congruence and simultaneous substitution use the maximum of their input
    heights, not the number of copied occurrences. The source checker and
    equality syntax are unchanged. These are native bounded witnesses, not
    deductions in ElementaryArithmetic. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes
  CertificateEqualityOperations CertificateConversionBounds CertificateParallelTraces.

Module CertificateParallelSpans.
Import NativeProofCodes.NativeProofCodes
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces.

Definition span {n} k (t u : Term nat n) :=
  exists v, path k t v /\ path k u v.

Lemma path_reflexive n k (t : Term nat n) : path k t t.
Proof. induction k; [constructor | econstructor; [constructor | exact IHk]]. Qed.

Lemma path_pad n k (t u : Term nat n) : path k t u ->
  forall j, k <= j -> path j t u.
Proof.
  intros H j E; replace j with (k + (j-k)) by lia.
  eapply path_append; [exact H | apply path_reflexive].
Qed.

Lemma span_reflexive n k (t : Term nat n) : span k t t.
Proof. exists t; split; apply path_reflexive. Qed.
Lemma span_symmetric n k (t u : Term nat n) : span k t u -> span k u t.
Proof. intros [v [H K]]; exists v; auto. Qed.
Lemma span_pad n k (t u : Term nat n) : span k t u ->
  forall j, k <= j -> span j t u.
Proof. intros [v [H K]] j E; exists v; split; eapply path_pad; eassumption. Qed.

Lemma span_transitive n k l (t u v : Term nat n) :
  span k t u -> span l u v -> span (k+l) t v.
Proof.
  intros [x [HX HU]] [y [HY HV]].
  destruct (rectangle _ _ _ _ HU _ _ HY) as [z [HXZ HYZ]].
  exists z; split; [|rewrite Nat.add_comm]; eapply path_append; eassumption.
Qed.

Lemma path_product n k (A A' : Term nat n) B B' :
  path k A A' -> path k B B' -> path k (Π A B) (Π A' B').
Proof.
  intro H; revert B B'; induction H; intros B B' K.
  - dependent elimination K; constructor.
  - dependent elimination K; econstructor; [apply par_step_pi; eassumption | auto].
Qed.
Lemma path_lambda n k (A A' : Term nat n) b b' :
  path k A A' -> path k b b' -> path k (lam A b) (lam A' b').
Proof.
  intro H; revert b b'; induction H; intros b b' K.
  - dependent elimination K; constructor.
  - dependent elimination K; econstructor; [apply par_step_lam; eassumption | auto].
Qed.
Lemma path_application n k (f f' u u' : Term nat n) :
  path k f f' -> path k u u' -> path k (app f u) (app f' u').
Proof.
  intro H; revert u u'; induction H; intros a a' K.
  - dependent elimination K; constructor.
  - dependent elimination K; econstructor; [apply par_step_app; eassumption | auto].
Qed.
Lemma path_substitution n k (B B' : Term nat (S n)) u u' :
  path k B B' -> path k u u' -> path k (B ◁ u) (B' ◁ u').
Proof.
  intro H; revert u u'; induction H; intros a a' K.
  - dependent elimination K; constructor.
  - dependent elimination K; econstructor;
      [apply Confluence.par_step_sub; eassumption | auto].
Qed.

Theorem product_span n k l (A A' : Term nat n) B B' :
  span k A A' -> span l B B' ->
  span (Nat.max k l) (Π A B) (Π A' B').
Proof.
  intros [C [HC HC']] [D [HD HD']]; exists (Π C D); split;
    apply path_product; (eapply path_pad; [eassumption | lia]).
Qed.
Theorem lambda_span n k l (A A' : Term nat n) b b' :
  span k A A' -> span l b b' ->
  span (Nat.max k l) (lam A b) (lam A' b').
Proof.
  intros [C [HC HC']] [d [HD HD']]; exists (lam C d); split;
    apply path_lambda; (eapply path_pad; [eassumption | lia]).
Qed.
Theorem application_span n k l (f f' u u' : Term nat n) :
  span k f f' -> span l u u' ->
  span (Nat.max k l) (app f u) (app f' u').
Proof.
  intros [g [HG HG']] [v [HV HV']]; exists (app g v); split;
    apply path_application; (eapply path_pad; [eassumption | lia]).
Qed.
Theorem substitution_span n k l (B B' : Term nat (S n)) u u' :
  span k B B' -> span l u u' ->
  span (Nat.max k l) (B ◁ u) (B' ◁ u').
Proof.
  intros [C [HC HC']] [v [HV HV']]; exists (C ◁ v); split;
    apply path_substitution; (eapply path_pad; [eassumption | lia]).
Qed.

Corollary fixed_body_span n k (B : Term nat (S n)) u u' :
  span k u u' -> span k (B ◁ u) (B ◁ u').
Proof.
  intro H; exact (substitution_span n 0 k B B u u' (span_reflexive (S n) 0 B) H).
Qed.

Theorem product_projection n k (A A' : Term nat n) B B' :
  span k (Π A B) (Π A' B') -> span k A A' /\ span k B B'.
Proof.
  intros [v [HS HT]].
  destruct (product_path _ _ _ _ _ HS) as [C [D [EV [HA HB]]]].
  destruct (product_path _ _ _ _ _ HT) as [C' [D' [EV' [HA' HB']]]].
  rewrite EV in EV'; injection EV' as E F; subst C' D'; split;
    [exists C | exists D]; auto.
Qed.

Theorem witnessed_span n (e : EqualityCode n) t u :
  witnessed e t u -> span (rounds e) t u.
Proof.
  intros [HC [ES ET]]; rewrite <- ES, <- ET; apply checked_join; exact HC.
Qed.

(** [equal_substitution] still erases to the same original sequential tree.
    Its endpoints have a shorter joining certificate independent of [nodes B]. *)
Theorem equal_substitution_short_span n (B : Term nat (S n)) e u u' :
  witnessed e u u' -> span (rounds e) (B ◁ u) (B ◁ u').
Proof. intro H; apply fixed_body_span, witnessed_span,H. Qed.

Theorem bounded_traces n k (t u : Term nat n) : span k t u ->
  exists v ps qs, length ps = k /\ length qs = k /\
    run ps t = Some v /\ run qs u = Some v /\
    trace_weight ps <= 3*k*tower k (nodes t) /\
    trace_weight qs <= 3*k*tower k (nodes u).
Proof.
  intros [v [HS HT]].
  destruct (path_trace _ _ _ _ HS) as [ps [HL [HR HM]]].
  destruct (path_trace _ _ _ _ HT) as [qs [KL [KR KM]]].
  exists v,ps,qs; repeat split; assumption.
Qed.

End CertificateParallelSpans.
Print Assumptions CertificateParallelSpans.substitution_span.
Print Assumptions CertificateParallelSpans.product_projection.
Print Assumptions CertificateParallelSpans.bounded_traces.

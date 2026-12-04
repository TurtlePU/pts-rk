(** Erase counted parallel witnesses to the ORIGINAL conversion checker.
    Product projection returns actual accepted equality trees, together with
    the shorter parallel spans. Re-erasing a span does not change the source
    deduction system. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes
  CertificateEqualityOperations CertificateConversionBounds CertificateParallelTraces
  CertificateParallelSpans ExplicitConversionBounds.
Import ListNotations.

Module CertificateParallelErasure.
Import NativeProofCodes.NativeProofCodes
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces
  CertificateParallelSpans.CertificateParallelSpans.
Import ListNotations.

Fixpoint erase {n} (p : instruction n) : EqualityCode n :=
  match p with
  | Stay t => Refl t
  | Product p q => eq_product (erase p) (erase q)
  | Lambda p q => eq_lambda (erase p) (erase q)
  | Application p q => eq_application (erase p) (erase q)
  | Beta A p q => Transitivity
      (eq_application (eq_lambda (Refl A) (erase p)) (erase q))
      (Reduce (Contract A (target p) (target q)))
  end.

Theorem erase_correct n (p : instruction n) :
  witnessed (erase p) (source p) (target p).
Proof.
  induction p; cbn [erase source target].
  - repeat split; reflexivity.
  - apply product_witnessed; assumption.
  - apply lambda_witnessed; assumption.
  - apply application_witnessed; assumption.
  - eapply trans_witnessed with (u := app (lam t (target p1)) (target p2)).
    + apply application_witnessed; [apply lambda_witnessed |];
        try assumption; repeat split; reflexivity.
    + repeat split; reflexivity.
Qed.

Theorem erase_rounds n (p : instruction n) : rounds (erase p) <= nodes (source p).
Proof.
  induction p; cbn [erase source nodes];
    rewrite ?ExplicitConversionBounds.ExplicitConversionBounds.product_rounds,
      ?ExplicitConversionBounds.ExplicitConversionBounds.lambda_rounds,
      ?ExplicitConversionBounds.ExplicitConversionBounds.application_rounds;
    cbn [rounds].
  all: try lia.
  rewrite ExplicitConversionBounds.ExplicitConversionBounds.application_rounds,
    ExplicitConversionBounds.ExplicitConversionBounds.lambda_rounds;
    cbn [rounds]; lia.
Qed.

Fixpoint erase_trace {n} (t : Term nat n) (ps : list (instruction n)) : EqualityCode n :=
  match ps with
  | [] => Refl t
  | p::ps => Transitivity (erase p) (erase_trace (target p) ps)
  end.

Theorem erase_trace_correct n (ps : list (instruction n)) : forall t u,
  run ps t = Some u -> witnessed (erase_trace t ps) t u.
Proof.
  induction ps as [|p ps IH]; intros t u H; cbn [run] in H.
  - injection H as E; subst u; repeat split; reflexivity.
  - destruct (term_eqb t (source p)) eqn:E; [|discriminate].
    apply term_eqb_correct in E; subst t; cbn [erase_trace].
    eapply trans_witnessed; [apply erase_correct | eapply IH; exact H].
Qed.

Theorem path_witness n k (t u : Term nat n) : path k t u ->
  exists e, witnessed e t u.
Proof.
  intro H; destruct (path_trace _ _ _ _ H) as [ps [_ [HR _]]].
  exists (erase_trace t ps); apply erase_trace_correct,HR.
Qed.

Theorem span_witness n k (t u : Term nat n) : span k t u ->
  exists e, witnessed e t u.
Proof.
  intros [v [HT HU]].
  destruct (path_witness _ _ _ _ HT) as [e HE],
    (path_witness _ _ _ _ HU) as [f HF].
  exists (Transitivity e (Symmetry f));
    eapply trans_witnessed; [exact HE | apply symmetry_witnessed,HF].
Qed.

Theorem project_product n (e : EqualityCode n) A A' B B' :
  witnessed e (Π A B) (Π A' B') ->
  exists a b, witnessed a A A' /\ witnessed b B B' /\
    span (rounds e) A A' /\ span (rounds e) B B'.
Proof.
  intro H; pose proof (witnessed_span _ _ _ _ H) as HS.
  apply product_projection in HS; destruct HS as [HA HB].
  destruct (span_witness _ _ _ _ HA) as [a EA],
    (span_witness _ _ _ _ HB) as [b EB].
  exists a,b; auto.
Qed.

End CertificateParallelErasure.
Print Assumptions CertificateParallelErasure.erase_correct.
Print Assumptions CertificateParallelErasure.erase_trace_correct.
Print Assumptions CertificateParallelErasure.project_product.

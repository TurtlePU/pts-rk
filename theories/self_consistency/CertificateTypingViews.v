(** Packet views of checked original certificates. Only conversion wrappers
    are stripped; literal annotations, contexts and classifier fields remain. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateEqualityOperations CertificatePackets CertificateInversion.

Module CertificateTypingViews.
Import NativeProofCodes.NativeProofCodes
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateInversion.CertificateInversion.

Definition link {n} (t : Term nat n) (e : option (EqualityCode n)) :=
  match e with None => Refl t | Some e => e end.
Lemma link_witnessed n (t u : Term nat n) e :
  connects e t u -> witnessed (link t e) t u.
Proof.
  destruct e; cbn [connects link]; [auto | intros ->; repeat split; reflexivity].
Qed.

Lemma sort_view n G s T (p : @CertificateFor n G (𝓤 s) T) :
  exists e, witnessed e (𝓤 0) T.
Proof.
  destruct (raw_checked p) as [HC [HS HT]].
  pose proof (peel_correct _ (raw p) G HC) as HP.
  destruct (peel (raw p)) as [q e]; cbn [fst snd] in HP.
  destruct HP as [HQ [HD [ES HE]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  exists (link (𝓤 0) e); apply link_witnessed; exact HE.
Qed.

Lemma product_view n G A B T (p : @CertificateFor n G (Π A B) T) :
  exists a b (pA : CertificateFor G A (𝓤 a))
    (pB : CertificateFor (G & A) B (𝓤 b)) e,
    witnessed e (𝓤 (Nat.max (S a) b)) T.
Proof.
  destruct (raw_checked p) as [HC [HS HT]].
  pose proof (peel_correct _ (raw p) G HC) as HP.
  destruct (peel (raw p)) as [q e]; cbn [fst snd] in HP.
  destruct HP as [HQ [HD [ES HE]]]; rewrite HS in ES; rewrite HT in HE.
  destruct q; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
  injection ES as EA EB; subst t t0.
  cbn [check] in HQ; repeat rewrite andb_true_iff in HQ.
  destruct HQ as [[[HA HB] MA] MB]; apply matchesb_correct in MA,MB.
  exists n0,n1, {| raw := q1; raw_checked := conj HA MA |},
    {| raw := q2; raw_checked := conj HB MB |},
    (link (𝓤 (Nat.max (S n0) n1)) e).
  apply link_witnessed; exact HE.
Qed.

Lemma variable_view n G i T (p : @CertificateFor n G (var i) T) :
  exists e, witnessed e (G !! i) T.
Proof.
  destruct (raw_checked p) as [HC [HS HT]].
  destruct (variable_conversion _ G (raw p) i T HC HS HT) as [e [HE _]].
  exists (link (G !! i) e); apply link_witnessed,HE.
Qed.

Lemma lambda_view n G A t T (p : @CertificateFor n G (lam A t) T) :
  exists a B (pA : CertificateFor G A (𝓤 a))
    (pb : CertificateFor (G & A) t B) e, witnessed e (Π A B) T.
Proof.
  destruct (raw_checked p) as [HC [HS HT]].
  destruct (lambda_conversion _ G (raw p) A t T HC HS HT)
    as [a [B [pA [pb [e [HA [MA [HB [MB [HE _]]]]]]]]]].
  exists a,B, {| raw := pA; raw_checked := conj HA MA |},
    {| raw := pb; raw_checked := conj HB MB |}, (link (Π A B) e).
  apply link_witnessed,HE.
Qed.

Lemma application_view n G f u T (p : @CertificateFor n G (app f u) T) :
  exists A B (pf : CertificateFor G f (Π A B))
    (pu : CertificateFor G u A) e, witnessed e (B ◁ u) T.
Proof.
  destruct (raw_checked p) as [HC [HS HT]].
  destruct (application_conversion _ G (raw p) f u T HC HS HT)
    as [A [B [pf [pu [e [HF [MF [HU [MU [HE _]]]]]]]]]].
  exists A,B, {| raw := pf; raw_checked := conj HF MF |},
    {| raw := pu; raw_checked := conj HU MU |}, (link (B ◁ u) e).
  apply link_witnessed,HE.
Qed.

End CertificateTypingViews.
Print Assumptions CertificateTypingViews.product_view.
Print Assumptions CertificateTypingViews.lambda_view.
Print Assumptions CertificateTypingViews.application_view.

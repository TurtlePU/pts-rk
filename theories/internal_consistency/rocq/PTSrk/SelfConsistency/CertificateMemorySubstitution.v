(** The actual six-rule certificate substitution is tracked by retained
    memory substitution. A variable image contributes its core; the source
    variable's retained type supplies the image's outer type payload. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateTypingMemory MemoryPruning
  PositiveNormalizationMemory PositiveNormalizationMemorySubstitution.

Module CertificateMemorySubstitution.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution
  CertificateTypingMemory.CertificateTypingMemory
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  MemoryPruning.MemoryPruning.

Definition memory_core {n} (m : memory n) :=
  match m with Keep t _=>t | _=>m end.
Definition certificate_core {n} (p : Certificate n) := memory_core (certificate_memory p).

Lemma memory_equation n (p : Certificate n) :
  certificate_memory p=Keep (certificate_core p) (embed (type p)).
Proof. destruct p;reflexivity. Qed.

Lemma core_erasure n (p : Certificate n) G :
  check G p=true -> erase (certificate_core p)=subject p.
Proof.
  intro H;pose proof (CertificateTypingMemory.CertificateTypingMemory.erasure _ _ _ H) as E.
  rewrite memory_equation in E;exact E.
Qed.

Lemma embed_renamed n (t : Term nat n) : forall m rho,
  embed (@rename nat n m rho t)=memory_rename rho (embed t).
Proof. induction t;intros;cbn [embed rename memory_rename];f_equal;auto. Qed.

Theorem renamed n (p : Certificate n) : forall m rho,
  certificate_memory (@rename_certificate n p m rho)=memory_rename rho (certificate_memory p).
Proof.
  induction p;intros m rho;
    cbn [rename_certificate certificate_memory attach_type memory_rename];
    unfold attach_type;cbn [memory_rename];
    rewrite ?IHp1,?IHp2;f_equal;try reflexivity;
    rewrite <- embed_renamed;f_equal;try reflexivity.
  cbn [type];symmetry;apply rename_subst.
Qed.

Lemma core_renamed n (p : Certificate n) m rho :
  certificate_core (@rename_certificate n p m rho)=memory_rename rho (certificate_core p).
Proof.
  unfold certificate_core;rewrite renamed;destruct p;reflexivity.
Qed.

Lemma core_lifted n m (s : Fin n -> Term nat m) qs A i :
  certificate_core (lift_certificates s qs A i)=
  memory_transpose (fun j=>certificate_core (qs j)) i.
Proof.
  dependent elimination i as [fzero|fsucc i];cbn [lift_certificates fin_match].
  - reflexivity.
  - apply core_renamed.
Qed.

Lemma embedded_replacement n m G D s qs (t : Term nat n) :
  @certificate_substitution n m G D s qs ->
  pruning (embed (replace s t))
    (memory_replace (fun i=>certificate_core (qs i)) (embed t)).
Proof.
  intro H;replace (replace s t) with
    (erase (memory_replace (fun i=>certificate_core (qs i)) (embed t))).
  - apply embedded_erasure.
  - rewrite erase_replace,erase_embed;apply replace_ext;intro i.
    destruct (H i) as [HC [ET EA]];rewrite (core_erasure _ _ _ HC);exact ET.
Qed.

Theorem replaced n (p : Certificate n) : forall G m D s qs,
  check G p=true -> certificate_substitution G D s qs ->
  pruning (certificate_memory (@replace_certificate n p m s qs))
    (memory_replace (fun i=>certificate_core (qs i)) (certificate_memory p)).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e];intros G m D s qs HC HS.
  all: pose proof (replace_certificate_checked _ _ _ _ _ _ _ HC HS) as HT;
    destruct HT as [_ [_ HT]];
    rewrite (memory_equation _ (replace_certificate _ _ _)),(memory_equation _ _);
    cbn [memory_replace];rewrite HT;apply prune_keep;
      [|exact (embedded_replacement _ _ G D s qs _ HS)].
  all: cbn [certificate_core memory_core certificate_memory attach_type replace_certificate memory_replace].
  all: try solve [apply reflexive].
  all: cbn [check] in HC;repeat rewrite andb_true_iff in HC;
    repeat match goal with H : _ /\ _ |- _=>destruct H end.
  all: constructor;[eapply IHp;eassumption|].
  - rewrite <- (memory_replace_ext _ _ (core_lifted _ _ s qs A)).
    eapply IHq;[eassumption|apply certificate_substitution_lift;exact HS].
  - rewrite <- (memory_replace_ext _ _ (core_lifted _ _ s qs A)).
    eapply IHq;[eassumption|apply certificate_substitution_lift;exact HS].
  - eapply IHq;eassumption.
  - eapply IHq;eassumption.
Qed.

End CertificateMemorySubstitution.
Print Assumptions CertificateMemorySubstitution.core_erasure.
Print Assumptions CertificateMemorySubstitution.renamed.
Print Assumptions CertificateMemorySubstitution.core_lifted.
Print Assumptions CertificateMemorySubstitution.embedded_replacement.
Print Assumptions CertificateMemorySubstitution.replaced.

(** Raw-data execution of the existing classifier reconstruction. This is a
    proof transformation, not a replacement typing checker. Agreement below
    relates it to [CertificateClassifier.reconstruct] on accepted inputs. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming CertificateSubstitution CertificatePackets CertificateClassifier
  CertificatePacketMass.

Module CertificateClassifierErasure.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificatePackets.CertificatePackets
  CertificateClassifier.CertificateClassifier CertificatePacketMass.CertificatePacketMass.

Definition result n := (nat * Certificate n)%type.
Definition output {n G A} (p : @Classifier n G A) : result n :=
  (projT1 p, raw (projT2 p)).
Definition environment {n G} (H : @ContextPacket n G) (i : Fin n) : result n :=
  output (H i).
Definition extend {n} (H : Fin n -> result n) a p : Fin (S n) -> result (S n) :=
  fin_match (a,rename_certificate p fsucc)
    (fun i => (fst (H i),rename_certificate (snd (H i)) fsucc)).
Fixpoint parts {n} (p : Certificate n) : (nat * (nat * (Certificate n * Certificate (S n))))%type :=
  match p with
  | ProductRule _ _ a b p q => (a,(b,(p,q)))
  | ConversionRule _ _ _ _ p _ _ => parts p
  | _ => (0,(0,(SortRule 0,SortRule 0)))
  end.
Fixpoint execute {n} (p : Certificate n) (G : Ctx nat n)
  (H : Fin n -> result n) : result n :=
  match p in Certificate k return Ctx nat k -> (Fin k -> result k) -> result k with
  | SortRule _ => fun G H => (0,SortRule 0)
  | VariableRule i _ => fun G H => H i
  | ProductRule _ _ a b _ _ => fun G H => (0,SortRule (Nat.max (S a) b))
  | AbstractionRule A t B a p q => fun G H =>
      let '(b,P) := execute q (G & A) (extend H a p) in
      (Nat.max (S a) b,ProductRule A B a b p P)
  | ApplicationRule t u A B p q => fun G H =>
      let '(a,(b,(PA,PB))) := parts (snd (execute p G H)) in
      (b,replace_certificate PB (fin_match u (@var nat _))
        (fin_match q (fun i => VariableRule i (G !! i))))
  | ConversionRule _ _ _ a _ q _ => fun G H => (a,q)
  end G H.

Lemma subject_transport n G A B s (p : @CertificateFor n G A (𝓤 s)) (e : A = B) :
  raw (eq_rect A (fun t => CertificateFor G t (𝓤 s)) p B e) = raw p.
Proof. destruct e; reflexivity. Qed.
Lemma output_transport n G A B (p : @Classifier n G A) (e : A = B) :
  output (eq_rect A (Classifier G) p B e) = output p.
Proof. destruct e; reflexivity. Qed.

Lemma extract_parts n (p : Certificate n) : forall G A B HP ES,
  let q := extract_product p G A B HP ES in
  parts p = (projT1 q,(projT1 (projT2 q),
    (raw (fst (projT2 (projT2 q))),raw (snd (projT2 (projT2 q)))))).
Proof.
  induction p as [n k|n i T|n T U a b p IHp q IHq|n T t U a p IHp q IHq|
    n t u T U p IHp q IHq|n t T U a p IHp q IHq e];
    intros G A B HP ES; cbn [subject] in ES; try discriminate.
  - injection ES as ET EU; subst T U.
    replace ES with (@eq_refl _ (Π A B)) by apply term_equality_unique.
    cbn [extract_product]; rewrite !term_transport_identity.
    repeat first [progress cbn [parts raw fst snd projT1 projT2 eq_rect_r eq_sym f_equal] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    reflexivity.
  - cbn [extract_product].
    repeat first [progress cbn [parts raw fst snd projT1 projT2] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    apply IHp.
Qed.

Lemma extension_environment n G A a (H : @ContextPacket n G)
  (p : CertificateFor G A (𝓤 a)) i :
  environment (extend_context H p) i = extend (environment H) a (raw p) i.
Proof.
  dependent elimination i as [fzero | fsucc j].
  - reflexivity.
  - unfold environment, output, extend; cbn.
    destruct (H j); reflexivity.
Qed.

Lemma execute_environment n (p : Certificate n) : forall G H K,
  (forall i, H i = K i) -> execute p G H = execute p G K.
Proof.
  induction p; intros G H K E; cbn [execute]; try reflexivity.
  - apply E.
  - rewrite (IHp2 (G & t) (extend H n0 p1) (extend K n0 p1)); [reflexivity |].
    intro i; dependent elimination i as [fzero | fsucc j]; [reflexivity |].
    cbn [extend fin_match]; rewrite E; reflexivity.
  - rewrite (IHp1 G H K E); reflexivity.
Qed.

Theorem reconstruct_erases n (p : Certificate n) : forall G H HC,
  output (reconstruct p G H HC) = execute p G (environment H).
Proof.
  induction p as [n i|n i T|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H HC.
  - reflexivity.
  - cbn [reconstruct execute]; apply output_transport.
  - reflexivity.
  - cbn [reconstruct execute].
    repeat match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end.
    match goal with |- context [reconstruct q ?G ?H ?HC] =>
      pose proof (IHq G H HC) as IH;
      destruct (reconstruct q G H HC) as [r Q] eqn:EQ end.
    unfold output in IH; cbn [projT1 projT2] in IH.
    erewrite execute_environment in IH; [rewrite <- IH | apply extension_environment].
    unfold output; cbn [product_certificate raw projT1 projT2 fst snd].
    f_equal; f_equal; unfold eq_rect_r; apply subject_transport.
  - cbn [reconstruct execute].
    repeat match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end.
    match goal with |- context [reconstruct p ?G ?H ?HC] =>
      pose proof (IHp G H HC) as IH;
      destruct (reconstruct p G H HC) as [r P] eqn:EP end.
    unfold output in IH; cbn [projT1 projT2] in IH; rewrite <- IH; cbn [snd].
    match goal with |- context [product_parts ?P] =>
      pose proof (extract_parts _ (raw P) _ _ _ (proj1 (raw_checked P))
        (proj1 (proj2 (raw_checked P)))) as HParts;
      fold (product_parts P) in HParts;
      destruct (product_parts P) as [a [b [PA PB]]] eqn:EParts end.
    cbn [projT1 projT2 fst snd] in HParts.
    unfold eq_rect_r in HParts; rewrite subject_transport in HParts.
    rewrite HParts; reflexivity.
  - cbn [reconstruct execute].
    repeat match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end.
    reflexivity.
Qed.

End CertificateClassifierErasure.
Print Assumptions CertificateClassifierErasure.reconstruct_erases.

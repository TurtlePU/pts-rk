(** Executable classifier extraction follows the original conversion spine.
    Rejected shapes return None; accepted packet extraction never does. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets CertificateMass CertificatePacketMass.

Module CertificateProductCost.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass.

Record ProductData n := { domain_rank:nat; codomain_rank:nat;
  domain_certificate:Certificate n; codomain_certificate:Certificate(S n) }.
Arguments domain_rank {n} _.
Arguments codomain_rank {n} _.
Arguments domain_certificate {n} _.
Arguments codomain_certificate {n} _.
Definition product_view {n G A B} (parts:@ProductParts n G A B) :=
  {| domain_rank:=projT1 parts;codomain_rank:=projT1(projT2 parts);
     domain_certificate:=raw(fst(projT2(projT2 parts)));
     codomain_certificate:=raw(snd(projT2(projT2 parts))) |}.

Fixpoint product_run {n} (p:Certificate n) : option(ProductData n)*nat :=
  match p with
  | ProductRule _ _ a b p q =>
      (Some {|domain_rank:=a;codomain_rank:=b;domain_certificate:=p;codomain_certificate:=q|},1)
  | ConversionRule _ _ _ _ p _ _ =>let r:=product_run p in(fst r,S(snd r))
  | _ =>(None,1)
  end.
Theorem extract_product_value n (p:Certificate n) : forall G A B HP ES,
  fst(product_run p)=Some(product_view(extract_product p G A B HP ES)).
Proof.
  induction p as [n k|n i T|n T U a b p IHp q IHq|n T t U a p IHp q IHq|
    n t u T U p IHp q IHq|n t T U a p IHp q IHq e];
    intros G A B HP ES;cbn [subject] in ES;try discriminate.
  - injection ES as ET EU;subst T U.
    replace ES with(@eq_refl _ (Π A B))by apply term_equality_unique.
    cbn [extract_product];rewrite !term_transport_identity.
    repeat first [progress cbn [product_view product_run raw fst snd projT1 projT2 eq_rect_r eq_sym f_equal] |
      match goal with |- context [match ?H with conj _ _ => _ end]=>destruct H end].
    reflexivity.
  - cbn [extract_product product_run fst].
    repeat first [progress cbn [raw fst snd projT1 projT2] |
      match goal with |- context [match ?H with conj _ _ => _ end]=>destruct H end].
    apply IHp.
Qed.
Theorem product_parts_value n G A B T (p:@CertificateFor n G(Π A B)T) :
  fst(product_run(raw p))=Some(product_view(product_parts p)).
Proof. apply extract_product_value. Qed.
Theorem product_work n (p:Certificate n) : snd(product_run p)<=certificate_mass p.
Proof. induction p;cbn [product_run certificate_mass snd];lia. Qed.

End CertificateProductCost.
Print Assumptions CertificateProductCost.product_parts_value.
Print Assumptions CertificateProductCost.product_work.

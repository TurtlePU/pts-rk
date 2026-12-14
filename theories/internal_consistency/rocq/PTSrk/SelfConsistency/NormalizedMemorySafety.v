(** Non-erasing memory with auxiliary normal contexts at binders. Every
    retained payload has actual auxiliary typing and an allowance bound. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts CertificateRenaming
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeRenaming
  NormalizedTypeReduction NormalizedOperationalRanks NormalizedRedexAllowance
  NormalizedAllowanceRenaming PositiveNormalizationMemory.

Module NormalizedMemorySafety.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedOperationalRanks.NormalizedOperationalRanks NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedAllowanceRenaming.NormalizedAllowanceRenaming
  PositiveNormalizationMemory.PositiveNormalizationMemory.

Definition TermBound {n} (G : Ctx nat n) t R :=
  exists T (P : typ G t T),allowance P<=R.

Fixpoint Safe {n} (t : memory n) (G : Ctx nat n) R : Prop :=
  TermBound G (erase t) R /\
  match t with
  | MPi A B|MLam A B=>exists N d,readN (erase A) d=Some N /\ Safe A G R /\ Safe B (G & N) R
  | MApp f u|Keep f u=>Safe f G R /\ Safe u G R
  | _=>True
  end.

Lemma safe_equation n (t : memory n) G R : Safe t G R =
  (TermBound G (erase t) R /\
   match t with
   | MPi A B|MLam A B=>exists N d,readN (erase A) d=Some N /\ Safe A G R /\ Safe B (G & N) R
   | MApp f u|Keep f u=>Safe f G R /\ Safe u G R
   | _=>True
   end).
Proof. destruct t;reflexivity. Qed.

Lemma safe_bound n (t : memory n) G R : Safe t G R -> TermBound G (erase t) R.
Proof. rewrite safe_equation;exact (fun H=>proj1 H). Qed.

Lemma bound_any n (G : Ctx nat n) t R T (P : typ G t T) :
  TermBound G t R -> allowance P<=R.
Proof.
  intros [U [Q HQ]];exact (eq_ind _ (fun x=>x<=R) HQ _ (allowance_unique _ _ _ _ Q _ P)).
Qed.

Lemma bound_renaming n m (G : Ctx nat n) (D : Ctx nat m) rho t R :
  wf D -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  TermBound G t R -> TermBound D (rename rho t) R.
Proof.
  intros WD HL [T [P HP]].
  pose (Q:=renamed _ _ _ _ P _ _ _ WD HL);exists (rename rho T),Q.
  exact (eq_ind_r (fun x=>x<=R) HP (allowance_renaming _ _ _ _ P _ _ _ WD HL _ Q)).
Qed.

Theorem safe_renaming n (t : memory n) : forall (G : Ctx nat n) R m (D : Ctx nat m) rho,
  wf D -> CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  Safe t G R -> Safe (memory_rename rho t) D R.
Proof.
  induction t;intros G R m D rho WD HL [HT HS].
  all:pose proof (bound_renaming _ _ _ _ _ _ _ WD HL HT) as HBound.
  all:rewrite <- erase_rename in HBound;split;[exact HBound|].
  - exact I.
  - destruct HS as [A [d [ER [HA HB]]]].
    destruct (safe_bound _ _ _ _ HB) as [T [PB HP]].
    destruct (body_domain _ _ _ _ _ PB) as [a PA].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HNA.
    pose (PA':=renamed _ _ _ _ PA _ _ _ WD HL).
    pose (WD':=wf_extend D (rename rho A) a PA' (normal_rename _ _ _ _ HNA)).
    exists (rename rho A),d;split.
    + rewrite erase_rename,(proj1 readback_rename),ER;reflexivity.
    + split;[eapply IHt1;eassumption|].
      eapply IHt2;[exact WD'|apply CertificateRenaming.CertificateRenaming.lookup_renaming_lift,HL|exact HB].
  - exact I.
  - destruct HS as [A [d [ER [HA HB]]]].
    destruct (safe_bound _ _ _ _ HB) as [T [PB HP]].
    destruct (body_domain _ _ _ _ _ PB) as [a PA].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HNA.
    pose (PA':=renamed _ _ _ _ PA _ _ _ WD HL).
    pose (WD':=wf_extend D (rename rho A) a PA' (normal_rename _ _ _ _ HNA)).
    exists (rename rho A),d;split.
    + rewrite erase_rename,(proj1 readback_rename),ER;reflexivity.
    + split;[eapply IHt1;eassumption|].
      eapply IHt2;[exact WD'|apply CertificateRenaming.CertificateRenaming.lookup_renaming_lift,HL|exact HB].
  - destruct HS as [HF HU];split;[eapply IHt1|eapply IHt2];eassumption.
  - destruct HS as [HF HU];split;[eapply IHt1|eapply IHt2];eassumption.
Qed.

Theorem safe_mono n (t : memory n) : forall (G : Ctx nat n) R S,
  R<=S -> Safe t G R -> Safe t G S.
Proof.
  induction t;intros G R S HRS [[T [P HP]] HS];split.
  all:try solve [exists T,P;lia].
  - exact I.
  - destruct HS as [A [d [ER [HA HB]]]];exists A,d;split;[exact ER|].
    split;[eapply IHt1|eapply IHt2];eassumption.
  - exact I.
  - destruct HS as [A [d [ER [HA HB]]]];exists A,d;split;[exact ER|].
    split;[eapply IHt1|eapply IHt2];eassumption.
  - destruct HS as [HF HU];split;[eapply IHt1|eapply IHt2];eassumption.
  - destruct HS as [HF HU];split;[eapply IHt1|eapply IHt2];eassumption.
Qed.

Corollary safe_weakened n (t : memory n) (G : Ctx nat n) R A a
  (PA : typ G A (𝓤 a)) (HA : normalb A=true) :
  Safe t G R -> Safe (memory_shift t) (G & A) R.
Proof.
  exact (safe_renaming _ _ _ _ _ _ fsucc (wf_extend G A a PA HA) (fun _=>eq_refl)).
Qed.

Theorem safe_embed : forall n (G : Ctx nat n) t T (P : typ G t T) R,
  allowance P<=R -> Safe (embed t) G R.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T) R,allowance P<=R -> Safe (embed t) G R)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW R HP;split;[exists (𝓤 0),(typ_sort G i W);exact HP|exact I].
    - intros n G i W IW R HP;split;[exists (G !! i),(typ_variable G i W);exact HP|exact I].
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB R HP.
      split.
      + cbn [erase];rewrite !erase_embed;eexists;exists (typ_product G Ann B A da a b PAnn HR PB);exact HP.
      + exists A,da;rewrite erase_embed;split;[exact HR|].
        cbn [allowance] in HP;split;[apply IHAnn|apply IHB];lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT R HP.
      split.
      + cbn [erase];rewrite !erase_embed;eexists;exists (typ_lambda G Ann t A B da a b PAnn HR PA PB HNB PT);exact HP.
      + exists A,da;rewrite erase_embed;split;[exact HR|].
        cbn [allowance] in HP;split;[apply IHAnn|apply IHT];lia.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE R HP.
      split.
      + cbn [erase];rewrite !erase_embed;eexists;exists (typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR HE);exact HP.
      + cbn [allowance] in HP;split;[apply IHF|apply IHU];lia.
  }
  exact (proj2 H).
Qed.

End NormalizedMemorySafety.
Print Assumptions NormalizedMemorySafety.bound_any.
Print Assumptions NormalizedMemorySafety.safe_renaming.
Print Assumptions NormalizedMemorySafety.safe_weakened.
Print Assumptions NormalizedMemorySafety.safe_embed.

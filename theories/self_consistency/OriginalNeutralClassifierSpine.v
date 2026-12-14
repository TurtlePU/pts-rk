(** Successive original application classifiers with exposed product heads.
    The classifier returned at one step is the input at the next. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateMass CertificateRankBounds CertificatePacketMass CertificatePacketRanks
  CertificateClassifierErasure CertificateCacheCorrectness ElementaryTowerEnvelopes.

Module OriginalNeutralClassifierSpine.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateRankBounds.CertificateRankBounds CertificatePacketRanks.CertificatePacketRanks
  CertificateClassifierErasure.CertificateClassifierErasure
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

(** Read the same product parts as the original classifier worker. Each
    argument is checked against its actual domain in the original context. *)
Inductive chain {n} (G : Ctx nat n) (R M : nat) :
    Certificate n -> list (Term nat n) -> Certificate n -> Prop :=
| stop q : chain G R M q nil q
| next A B r u a b (Q : CertificateFor G (Π A B) (𝓤 r)) (U : CertificateFor G u A)
    (PA : CertificateFor G A (𝓤 a)) (PB : CertificateFor (G&A) B (𝓤 b)) us q :
    product_parts Q=existT _ a (existT _ b (PA,PB)) ->
    certificate_mass (raw U)<=M -> certificate_rank (raw U)<=R ->
    chain G R M (raw (substitution_certificate PB U)) us q ->
    chain G R M (raw Q) (List.cons u us) q.

Lemma one n (G : Ctx nat n) A B r u a b (Q : CertificateFor G (Π A B) (𝓤 r))
  (U : CertificateFor G u A) (PA : CertificateFor G A (𝓤 a))
  (PB : CertificateFor (G&A) B (𝓤 b)) R M :
  product_parts Q=existT _ a (existT _ b (PA,PB)) ->
  context_mass G<=M -> certificate_mass (raw U)<=M ->
  context_rank G<=R -> certificate_rank (raw Q)<=R -> certificate_rank (raw U)<=R ->
  certificate_mass (raw (substitution_certificate PB U))+M+4 <= (certificate_mass (raw Q)+M+4)^4 /\
  certificate_rank (raw (substitution_certificate PB U))<=R.
Proof.
  intros EP MG MU RG RQ RU.
  pose proof (product_parts_mass _ _ _ _ _ Q) as Hm; rewrite EP in Hm; cbn [fst snd projT2] in Hm.
  pose proof (product_parts_rank _ _ _ _ _ Q) as Hr; rewrite EP in Hr;
    cbn [parts_rank maximum fold_right fst snd projT1 projT2] in Hr.
  pose proof (typed_subject_mass _ _ _ _ U).
  split.
  - pose proof (substitution_packet_mass _ _ _ _ _ _ PB U) as HS.
    set (x:=certificate_mass (raw Q)+M+4).
    assert (HMq : certificate_mass (raw PB)<=certificate_mass (raw Q))
      by (eapply Nat.le_trans; [apply Nat.le_add_l|exact Hm]).
    assert (HB : certificate_mass (raw PB)<=x) by (unfold x; clear -HMq; lia).
    assert (HI : certificate_mass (raw U)+context_mass G+3+(S (nodes u))*certificate_mass (raw PB)<=3*x*x).
    { assert (S (nodes u)<=x) by (unfold x; clear -H MU; lia).
      assert (S (nodes u)*certificate_mass (raw PB)<=x*x) by (apply Nat.mul_le_mono; assumption).
      assert (certificate_mass (raw U)+context_mass G+3<=2*x) by (unfold x; clear -MG MU; lia).
      assert (1<=x) by (unfold x; lia). nia. }
    assert (Hstep : certificate_mass (raw (substitution_certificate PB U))<=x*(3*x*x)).
    { eapply Nat.le_trans; [exact HS|apply Nat.mul_le_mono; assumption]. }
    assert (X : 4<=x /\ M+4<=x) by (unfold x; lia).
    assert (L : x^1<=x^3) by (apply Nat.pow_le_mono_r; lia).
    assert (T : 4*x^3<=x*x^3) by (apply Nat.mul_le_mono_r; lia).
    clearbody x; clear -Hstep X L T; cbn [Nat.pow] in *; nia.
  - repeat rewrite Nat.max_lub_iff in Hr; apply substitution_packet_rank; intuition lia.
Qed.

Theorem bounded n (G : Ctx nat n) R M q us w : chain G R M q us w ->
  context_mass G<=M -> context_rank G<=R -> certificate_rank q<=R ->
  certificate_mass w+M+4 <= (certificate_mass q+M+4)^(4^length us) /\
  certificate_rank w<=R.
Proof.
  intro H; induction H as [q|A B r u a b Q U PA PB us q EP MU RU tail IH]; intros HG RG RQ.
  - cbn [length Nat.pow]; split; lia.
  - destruct (one _ _ _ _ _ _ _ _ Q U PA PB R M EP HG MU RG RQ RU) as [HM HR].
    destruct (IH HG RG HR) as [HT RT]; split; [|exact RT].
    eapply Nat.le_trans; [exact HT|].
    eapply Nat.le_trans with (m:=((certificate_mass (raw Q)+M+4)^4)^(4^length us)).
    + apply Nat.pow_le_mono_l, HM.
    + rewrite <-Nat.pow_mul_r; cbn [length]; rewrite Nat.pow_succ_r'; reflexivity.
Qed.

Fixpoint apply_spine {n} (f : Term nat n) (us : list (Term nat n)) :=
  match us with nil=>f |List.cons u rest=>apply_spine (app f u) rest end.

(** Starting with the actual result of classifying a function, every edge
    builds an original checked application. The final classifier is the
    literal output of the original compiler on that composite certificate. *)
Theorem execution n (G : Ctx nat n) H R M q us w :
  CertificateCacheCorrectness.CertificateCacheCorrectness.valid_environment G H ->
  chain G R M q us w ->
  forall f T (F : CertificateFor G f T) r, execute (raw F) G H=(r,q) ->
    exists T' (P : CertificateFor G (apply_spine f us) T') r', execute (raw P) G H=(r',w).
Proof.
  intros HE HC; induction HC as [q|A B r u a b Q U PA PB us w EQ MU RU tail IH];
    intros f T F s EF.
  - exists T,F,s; exact EF.
  - pose proof (CertificateCacheCorrectness.CertificateCacheCorrectness.execution_classifier
      _ (raw F) G H (proj1 (raw_checked F)) HE) as CL.
    rewrite (proj2 (proj2 (raw_checked F))),EF in CL; destruct CL as [_ [ET _]].
    cbn [snd] in ET; rewrite (proj1 (proj2 (raw_checked Q))) in ET; subst T.
    pose proof (extract_parts _ (raw Q) _ _ _ (proj1 (raw_checked Q))
      (proj1 (proj2 (raw_checked Q)))) as XP; fold (product_parts Q) in XP; rewrite EQ in XP.
    apply (IH _ _ (application_certificate F U) b).
    cbn [application_certificate raw execute]; rewrite EF; cbn [snd]; rewrite XP; reflexivity.
Qed.

Lemma spine_length n us (f : Term nat n) : length us+nodes f<=nodes (apply_spine f us).
Proof. revert f; induction us as [|u us IH]; intro f; cbn [length apply_spine]; [lia|].
  specialize (IH (app f u)); cbn [nodes] in IH; lia. Qed.

Theorem mass_tower h M Q j : M<=tower h 2 -> Q<=tower h 2 -> j<=tower h 2 ->
  (Q+M+4)^(4^j)<=tower (h+11) 2.
Proof.
  intros HM HQ HJ; pose (e:=Power (Sum (Sum (Input 0) (Input 1)) (Constant 4))
    (Power (Constant 4) (Input 2))).
  pose (v i:=match i with 0=>Q|1=>M|_=>j end).
  assert (HI : forall i,v i<=tower h 2) by (intros [|[|i]]; assumption).
  pose proof (expression_bound e h 4 v ltac:(intro i; eapply Nat.le_trans;
    [exact (HI i)|apply tower_monotone; lia])
    ltac:(unfold e; reflexivity)) as HE.
  change ((Q+M+4)^(4^j)<=tower (h+9) 7) in HE.
  eapply Nat.le_trans; [exact HE|]. replace (h+11) with (h+9+2) by lia.
  rewrite (tower_composition (h+9) 2 2); apply tower_monotone; change (7<=16); lia.
Qed.

Theorem spine_budget n (G : Ctx nat n) R M h (f : Term nat n) q us w :
  chain G R M q us w -> context_mass G<=M -> context_rank G<=R -> certificate_rank q<=R ->
  M<=tower h 2 -> certificate_mass q<=tower h 2 -> nodes (apply_spine f us)<=tower h 2 ->
  certificate_mass w<=tower (h+11) 2 /\ certificate_rank w<=R.
Proof.
  intros H MG RG RQ HM HQ HS; destruct (bounded _ _ _ _ _ _ _ H MG RG RQ) as [HW HR].
  pose proof (spine_length _ us f) as Hlen.
  pose proof (mass_tower h M (certificate_mass q) (length us) HM HQ ltac:(lia)).
  split; lia.
Qed.
End OriginalNeutralClassifierSpine.
Print Assumptions OriginalNeutralClassifierSpine.one.
Print Assumptions OriginalNeutralClassifierSpine.execution.
Print Assumptions OriginalNeutralClassifierSpine.spine_budget.

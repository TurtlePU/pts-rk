(** Normalized contexts and their grade/allowance bounds follow the actual
    scoped certificate focus. No context-normalization premise is added to
    a query on a checked closed certificate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateSubstitution CertificateRankBounds
  CertificateSkeletonViews CertificateSkeletonEndpointCost CertificateScopedFocus
  NormalizedSourcePackets NormalizedPacketAllowance NormalizedCertificateResources.
Module NormalizedScopeResources.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution CertificateRankBounds.CertificateRankBounds
  CertificateSkeletonViews.CertificateSkeletonViews CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateScopedFocus.CertificateScopedFocus NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedPacketAllowance.NormalizedPacketAllowance NormalizedCertificateResources.NormalizedCertificateResources.

Definition context_limit x R:=match x with Place G _=>
  exists D (H : ContextData G D),ContextLimit (S R) G D end.
Lemma child_context n (G D : Ctx nat n) p side y R (H : ContextData G D) :
  check G p=true -> certificate_rank p<=R -> ContextLimit (S R) G D ->
  child side G p=Some y -> context_limit y R.
Proof.
  destruct p as [n i|n i A|n A B a b pA pB|n A body B a pA pb|
    n f u A B pf pu|n t A B a p q e];cbn [child];try discriminate;
    intros HC HR HG E;cbn [check] in HC;repeat rewrite andb_true_iff in HC;
    destruct HC as [[[HP HQ] EP] EQ];apply matchesb_correct in EP;
    cbn [certificate_rank maximum fold_right] in HR.
  - destruct side;injection E as <-;cbn [context_limit].
    + destruct (checked_extension _ _ _ pA A a R H (conj HP EP) (ltac:(lia)) (ltac:(lia)) HG)
        as [AN [HA HL]];exists (D & AN),HA;exact HL.
    + exists D,H;exact HG.
  - destruct side;injection E as <-;cbn [context_limit].
    + destruct (checked_extension _ _ _ pA A a R H (conj HP EP) (ltac:(lia)) (ltac:(lia)) HG)
        as [AN [HA HL]];exists (D & AN),HA;exact HL.
    + exists D,H;exact HG.
  - destruct side;injection E as <-;cbn [context_limit];exists D,H;exact HG.
Qed.
Theorem descend_context side x y R :
  place_checked x -> place_rank x<=R -> context_limit x R ->
  fst (descend side x)=Some y -> context_limit y R.
Proof.
  destruct x as [n G p];cbn [place_checked place_rank context_limit descend fst].
  intros HC HR [D [H HG]];rewrite head_value;intro E.
  pose proof (head_rank _ p) as HP;destruct (head_view _ p G HC) as [HH _].
  exact (child_context _ _ _ _ side y R H HH (ltac:(lia)) HG E).
Qed.
Theorem locate_context path : forall x y R,
  place_checked x -> place_rank x<=R -> context_limit x R ->
  fst (locate path x)=Some y -> context_limit y R.
Proof.
  induction path as [|side path IH];intros x y R HC HR HG;cbn [locate fst].
  - intro E;injection E as <-;exact HG.
  - destruct (fst (descend side x)) as [z|] eqn:E;cbn [fst];[|discriminate].
    apply IH;[exact (descend_checked _ _ _ HC E)|
      pose proof (descend_rank _ _ _ E);lia|exact (descend_context _ _ _ _ HC HR HG E)].
Qed.
Corollary closed_focus (p : Certificate 0) path y R :
  check ε p=true -> certificate_rank p<=R -> fst (locate path (Place ε p))=Some y -> context_limit y R.
Proof.
  intros HC HR E;apply (locate_context path (Place ε p) y R HC);[cbn [place_rank context_rank];lia| |exact E].
  exists ε,context_empty;apply context_empty_limit.
Qed.
End NormalizedScopeResources.
Print Assumptions NormalizedScopeResources.descend_context.
Print Assumptions NormalizedScopeResources.locate_context.
Print Assumptions NormalizedScopeResources.closed_focus.

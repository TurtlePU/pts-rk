(** Locate each active worker input in a genuine reduct of its starting
    subject. Completed earlier siblings determine the enclosing binder or
    function. A beta reset stays at the same address of the new reduct. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk Require Import Syntax Context AbstractRewriting Reduction Congruence.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes ExplicitProofChecker
  ExplicitRuleCodes ProofBinaryCodec ExplicitCompilerPayloadCache
  NormalFormPartialCalls PositiveNormalizationReductionProfile ScopedTermZipper
  CertificatePackets CertificateHereditaryCache CertificateStructureMass CertificateSpanPackets
  AlternatingClassifierExposure ClassifierExposureWitnesses PositiveNormalizationSuppliedTower
  CertificateScopedFocus BinaryTransportExecution BinaryReductClassifierOrigins BinaryReductApplicationOrigins.

Module PartialWorkerReductOrigins.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets NormalFormPartialCalls.NormalFormPartialCalls
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ScopedTermZipper.ScopedTermZipper CertificateScopedFocus.CertificateScopedFocus.

Definition depth (c:call) := match c with @Replace _ _ n _ _ | @Apply _ n _ _ => n end.
Definition subject_of (c:call) : Term nat (depth c) :=
  match c as x return Term nat (depth x) with
  | Replace _ t sigma=>replace sigma t | Apply _ f u=>app f u end.
Definition located {m} (source:Term nat m) c := exists z:zipper (depth c) m,
  reduces_to nat m source (plug z (subject_of c)).

Lemma lift_reduction n m (z:zipper n m) : forall t v,
  reduces_to nat n t v -> reduces_to nat m (plug z t) (plug z v).
Proof.
  induction z;intros t0 v path;cbn [plug];try assumption.
  all:apply IHz;first [apply Π_cong_l|apply Π_cong_r|apply λ_cong_l|apply λ_cong_r|apply app_cong_l|apply app_cong_r];exact path.
Qed.

Theorem next m (source:Term nat m) c d : calls c d -> located source c -> located source d.
Proof.
  intros edge;destruct edge;intros [z R];cbn [depth subject_of bind replace] in *.
  - destruct kind;[exists (ZPiLeft z (replace (transpose sigma) b))|exists (ZLamLeft z (replace (transpose sigma) b))];exact R.
  - pose proof (proj1 work_reduces _ _ _ _ _ _ _ H) as RV.
    destruct kind;[exists (ZPiRight z v)|exists (ZLamRight z v)];cbn [plug].
    all:eapply rtc_trans;[exact R|apply lift_reduction;first [apply Π_cong_l|apply λ_cong_l];exact RV].
  - exists (ZAppLeft z (replace sigma u));exact R.
  - exists (ZAppRight z x);cbn [plug]. eapply rtc_trans;[exact R|].
    apply lift_reduction,app_cong_l. exact (proj1 work_reduces _ _ _ _ _ _ _ H).
  - exists z;eapply rtc_trans;[exact R|]. apply lift_reduction.
    eapply rtc_trans with (y:=app x (replace sigma u)).
    + change (reduces_to nat n (app (replace sigma f) (replace sigma u)) (app x (replace sigma u))).
      apply app_cong_l;exact (proj1 work_reduces _ _ _ _ _ _ _ H).
    + change (reduces_to nat n (app x (replace sigma u)) (app x y)).
      apply app_cong_r;exact (proj1 work_reduces _ _ _ _ _ _ _ H0).
  - exists z;eapply rtc_trans;[exact R|]. apply lift_reduction,rtc_in,step_beta.
Qed.

Theorem reachable m (source:Term nat m) c d : RTC calls c d -> located source c -> located source d.
Proof. intro path;induction path;intro loc;[exact loc|apply IHpath;eapply next;eassumption]. Qed.

Lemma initial r n (t:Term nat n) : located t (Replace r t (fun i=>var i)).
Proof. exists Top;cbn [subject_of plug];rewrite replace_var;constructor. Qed.

Section Binary.
Variable c:StructuralCodes.code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A:Term nat 0.
Variable E:ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Variable p:nat.
Let src:=ExplicitCompilerPayloadCache.ExplicitCompilerPayloadCache.ready_translation c HC t A E.
Let L:=ProofBinaryCodec.bitlength p.
Let M:=BinaryTransportExecution.BinaryTransportExecution.resource_bound L.

Theorem input_origin root d v : ProofBinaryCodec.decode p=Some c -> located (subject src) root ->
  RTC calls root d -> reduces_to nat (depth d) (subject_of d) v ->
  exists (z:zipper (depth d) 0) out F,
    reduces_to nat 0 (subject src) (plug z v) /\
    fst (locate (address z) (Place ε out))=Some (Place (scope z ε) F) /\ subject F=v /\
    BinaryReductClassifierOrigins.origin (scope z ε) F (L+5) M.
Proof.
  intros HD at_root path HR. destruct (reachable _ _ _ _ path at_root) as [z RD].
  assert (RS:reduces_to nat 0 (subject src) (plug z v)) by
    (eapply rtc_trans;[exact RD|apply lift_reduction,HR]).
  destruct (rtc_steps _ _ _ RS) as [k SK].
  destruct (BinaryReductApplicationOrigins.occurrences c HC t A E p k _ HD SK) as (ss & out & _ & _ & _ & occ).
  destruct (occ _ z v eq_refl) as (F & EF & EV & orig).
  exists z,out,F;auto.
Qed.

(** Both complete numerical proof codes, including equality witnesses, fit a
    polynomial-height tower. The selected visible proof computes the selected
    classifier, even if its equality witnesses were rebuilt for compactness. *)
Theorem input_codes root d v : ProofBinaryCodec.decode p=Some c -> located (subject src) root ->
  RTC calls root d -> reduces_to nat (depth d) (subject_of d) v ->
  let h:=PositiveNormalizationSuppliedTower.cubic_height 8 500 L in
  exists (z:zipper (depth d) 0) H C,
    reduces_to nat 0 (subject src) (plug z v) /\
    ClassifierExposureWitnesses.witnesses (scope z ε) H v C (tower (h+L+85) 2).
Proof.
  intros HD at_root path HR h. destruct (input_origin root d v HD at_root path HR)
    as (z & out & F & RS & EF & Ev & H & r & Q & env & checked & ready & exec & CQ &
        BF & BQ & JG & JF & JQ & MF & MQ).
  pose (G:=scope z ε).
  assert (matches_F:matches F v (type F)) by (split;[exact Ev|reflexivity]).
  pose (P:={| raw:=F;raw_checked:=conj checked matches_F |} : CertificateFor G v (type F)).
  assert (carried:AlternatingClassifierExposure.carries G H (L+5) v (type F) M).
  { exists r,P,Q;cbn [P raw];split;[exact exec|]. split; [apply CertificateHereditaryCache.cached_core, (proj1 ready)|].
    split;[exact CQ|]. split;[exact BF|]. split;[exact BQ|]. split;[exact JF|].
    split;[exact JQ|]. change (CertificateStructureMass.structure_mass F<=M /\ CertificateStructureMass.structure_mass (raw Q)<=M). lia. }
  assert (small:=ClassifierExposureWitnesses.serialize _ G H (L+5) M M v (type F)
    env JG ltac:(unfold G;lia) (Nat.le_refl _) carried).
  assert (height:forall j,j<=tower j 2).
  { assert (exp:forall x,S x<=2^x) by (induction x;[reflexivity|rewrite Nat.pow_succ_r';lia]).
    induction j;[cbn;lia|cbn [tower];specialize (exp (tower j 2));lia]. }
  assert (rank:L+5<=tower h 2).
  { eapply Nat.le_trans;[|apply height]. unfold h,PositiveNormalizationSuppliedTower.cubic_height;cbn [Nat.pow];nia. }
  pose proof (ClassifierExposureWitnesses.numerical_ceiling (L+5) M h (Nat.le_refl _) rank) as bound.
  replace (h+(L+5)+80) with (h+L+85) in bound by lia.
  destruct small as (s & F' & P' & EQ & FC & PC & NF & NP).
  exists z,H,(type F);split;[exact RS|]. exists s,F',P';split;[exact EQ|]. split;[exact FC|]. split;[exact PC|].
  split; eapply Nat.lt_le_trans;[exact NF|exact bound|exact NP|exact bound].
Qed.

Theorem application_origin root d (f u:Term nat (depth d)) :
  ProofBinaryCodec.decode p=Some c -> located (subject src) root -> RTC calls root d ->
  reduces_to nat (depth d) (subject_of d) (app f u) ->
  exists (z:zipper (depth d) 0) P, reduces_to nat 0 (subject src) (plug z (app f u)) /\
    BinaryReductApplicationOrigins.application_data _ (scope z ε) f u P (L+5) M.
Proof.
  intros HD at_root path HR. destruct (input_origin root d _ HD at_root path HR)
      as (z & out & F & Rs & EF & sub & orig).
  exists z,F;split;[exact Rs|apply BinaryReductApplicationOrigins.application;assumption].
Qed.
(** The freshly substituted body is itself the next worker input. The
    extracted certificate also carries its actual classifier and declarations. *)
Corollary beta_input root r n (Ann:Term nat n) (b:Term nat (S n)) u :
  ProofBinaryCodec.decode p=Some c -> located (subject src) root ->
  RTC calls root (Apply (S r) (lam Ann b) u) ->
  exists (z:zipper n 0) out F, reduces_to nat 0 (subject src) (plug z (b ◁ u)) /\
    fst (locate (address z) (Place ε out))=Some (Place (scope z ε) F) /\
    subject F=b ◁ u /\ BinaryReductClassifierOrigins.origin (scope z ε) F (L+5) M.
Proof.
  intros HD at_root path.
  pose (child:=Replace r b (@push nat 0 n u)).
  assert (edge:RTC calls root child) by
    (eapply rtc_trans;[exact path|apply rtc_in;apply contract]).
  exact (input_origin root child (b ◁ u) HD at_root edge (rtc_refl _ _)).
Qed.

Corollary original_replacement r d (f u:Term nat (depth d)) :
  ProofBinaryCodec.decode p=Some c ->
  RTC calls (Replace r (subject src) (fun i=>var i)) d ->
  reduces_to nat (depth d) (subject_of d) (app f u) ->
  exists (z:zipper (depth d) 0) P, reduces_to nat 0 (subject src) (plug z (app f u)) /\
    BinaryReductApplicationOrigins.application_data _ (scope z ε) f u P (L+5) M.
Proof. intros HD path HR;exact (application_origin _ _ _ _ HD (initial r _ _) path HR). Qed.
End Binary.
End PartialWorkerReductOrigins.
Print Assumptions PartialWorkerReductOrigins.reachable.
Print Assumptions PartialWorkerReductOrigins.initial.
Print Assumptions PartialWorkerReductOrigins.input_origin.
Print Assumptions PartialWorkerReductOrigins.input_codes.
Print Assumptions PartialWorkerReductOrigins.application_origin.
Print Assumptions PartialWorkerReductOrigins.beta_input.
Print Assumptions PartialWorkerReductOrigins.original_replacement.

(** The ACTUAL unchecked stream worker does not increase total tree mass.
    Closing a root rewrite removes a lambda/application frame, so every
    successful root rewrite strictly decreases the original certificate size.
    No acceptance, output Analysis, or original normalization is a premise.
    These are external arithmetic/operational theorems, not native programs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceSubstitutionTransform ResourceSubstitutionComputedBeta.
Import ListNotations.

Module ResourceSubstitutionDescent.
Import ResourceTyping.ResourceTyping
  ResourceSubstitutionTransform.ResourceSubstitutionTransform
  ResourceSubstitutionComputedBeta.ResourceSubstitutionComputedBeta.

Fixpoint stream_mass (qs:list code) : nat :=
  match qs with []=>0 | q::rest=>code_size q+stream_mass rest end.

Lemma walk_list_mass visit :
  (forall d stream output used rest,
    visit d stream=Done output used rest ->
    code_size output+stream_mass rest<=code_size d+stream_mass stream) ->
  forall ds stream output used rest,
    walk_list visit ds stream=Done output used rest ->
    code_size output+stream_mass rest<=code_size ds+stream_mass stream.
Proof.
  intro HV;fix IH 1;intros ds stream output used rest H.
  destruct ds as[t|h fields].
  - destruct t;try discriminate;inversion H;subst;cbn[code_size rnil];lia.
  - destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[q|q tail];[discriminate|].
    cbn[walk_list]in H.
    destruct(visit q stream)as[q' used1 rest1|why]eqn:HQ;[|discriminate].
    destruct(walk_list visit tail rest1)as[tail' used2 rest2|why]eqn:HT;
      [|discriminate].
    inversion H;subst output used rest.
    pose proof(HV _ _ _ _ _ HQ)as Hq.
    pose proof(IH _ _ _ _ _ HT)as Ht.
    cbn[rcons code_size];lia.
Qed.

(** The suffix is charged on the LEFT, so two consecutive recursive calls
    cancel their actual intermediate stream. Replacement certificates remain
    opaque; their size is charged only when they leave that stream. *)
Theorem walk_mass n(M:Term nat n) : forall k d stream output used rest,
  walk k M d stream=Done output used rest ->
  code_size output+stream_mass rest<=code_size d+stream_mass stream.
Proof.
  induction M as[n r|n A IHA B IHB|n i|n ann IHann body IHbody|n f IHf u IHu];
    intros k d stream output used rest H.
  - destruct d as[t|h a];[destruct t;try discriminate|discriminate].
    inversion H;subst;cbn[rconst code_size];lia.
  - discriminate.
  - destruct d as[t|h A];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    cbn[walk]in H;destruct(fin_number i=?k)eqn:HE.
    + destruct stream as[|q qs];[discriminate|].
      inversion H;subst;cbn[stream_mass code_size];lia.
    + inversion H;subst;cbn[rvar code_size];lia.
  - destruct d as[t|h db];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    cbn[walk]in H.
    destruct(walk(S k)body db stream)as[out used1 rest1|why]eqn:HB;
      [|discriminate].
    inversion H;subst output used rest.
    pose proof(IHbody _ _ _ _ _ _ HB)as Hb.
    cbn[rabs code_size];lia.
  - destruct d as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|df ds];[discriminate|].
    cbn[walk]in H.
    destruct(walk k f df stream)as[df' used1 rest1|why]eqn:HF;
      [|discriminate].
    destruct(walk_list(walk k u)ds rest1)as[ds' used2 rest2|why]eqn:HD;
      [|discriminate].
    inversion H;subst output used rest.
    pose proof(IHf _ _ _ _ _ _ HF)as Hf.
    pose proof(walk_list_mass(walk k u)(IHu k) _ _ _ _ _ HD)as Hd.
    cbn[rapp code_size];lia.
Qed.

Lemma read_stream_size ds : forall qs, read_stream ds=Some qs ->
  code_size ds=1+3*length qs+stream_mass qs.
Proof.
  revert ds;fix IH 1;intros ds qs H.
  destruct ds as[t|h fields].
  - destruct t;try discriminate;inversion H;reflexivity.
  - destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|q tail];[discriminate|].
    cbn[read_stream]in H.
    destruct(read_stream tail)as[rest|]eqn:HT;[|discriminate].
    inversion H;subst qs;pose proof(IH _ _ HT)as Ht.
    cbn[code_size stream_mass length];lia.
Qed.

Theorem contract_beta_decreases n(body:Term nat(S n)) input output used :
  contract_beta body input=Rewritten output used ->
  code_size output<code_size input.
Proof.
  destruct input as[t|h fields];[discriminate|].
  destruct h as[t|h a];[destruct t;try discriminate|discriminate].
  destruct fields as[t|df ds];[discriminate|].
  destruct df as[t|h db];[discriminate|].
  destruct h as[t|h a];[destruct t;try discriminate|discriminate].
  cbn[contract_beta].
  destruct(read_stream ds)as[qs|]eqn:HR;[|discriminate].
  unfold close_walk.
  destruct(walk 0 body db qs)as[out uses rest|why]eqn:HW;
    [|discriminate].
  destruct rest as[|q rest];[|discriminate].
  intro H;inversion H;subst output used.
  pose proof(walk_mass _ body _ _ _ _ _ _ HW)as HM.
  pose proof(read_stream_size _ _ HR)as HS.
  cbn[stream_mass]in HM;cbn[code_size];lia.
Qed.

End ResourceSubstitutionDescent.
Print Assumptions ResourceSubstitutionDescent.walk_list_mass.
Print Assumptions ResourceSubstitutionDescent.walk_mass.
Print Assumptions ResourceSubstitutionDescent.read_stream_size.
Print Assumptions ResourceSubstitutionDescent.contract_beta_decreases.

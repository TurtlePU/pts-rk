(** Actual constant-time access to a retained classifier after scoped focus.
    The answer contains its original context, subject, grade and certificate.
    This constructs data; it does not assume any classifier grade equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateSubstitution CertificateMass CertificateRankBounds
  CertificateStructureMass CertificateHereditaryCache CertificatePayloadCache CertificateScopedFocus.

Module CertificateFocusedClassifier.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds CertificateStructureMass.CertificateStructureMass
  CertificateHereditaryCache.CertificateHereditaryCache CertificatePayloadCache.CertificatePayloadCache
  CertificateScopedFocus.CertificateScopedFocus.

Inductive answer : Type :=
| Answer {n : nat} : Ctx nat n -> Term nat n -> nat -> Certificate n -> answer.
Definition answer_mass a := match a with Answer G t _ p=>context_mass G+nodes t+structure_mass p end.
Definition answer_full_mass a := match a with Answer G t _ p=>context_mass G+nodes t+certificate_mass p end.
Definition answer_rank a := match a with Answer G t r p=>
  Nat.max (context_rank G) (Nat.max (maxRankLiteral t) (Nat.max r (certificate_rank p))) end.
Definition answer_valid a := match a with Answer G t r p=>checked G p t (𝓤 r) /\ cached p end.

Definition classifier x : option answer :=
  match x with Place G p=>
    match p in Certificate k return Ctx nat k->option answer with
    | ConversionRule _ _ B a _ q _=>fun G=>Some (Answer G B a q)
    | _=>fun _=>None end G
  end.
Definition query path x : option answer*nat :=
  let f:=locate path x in
  (match fst f with Some y=>classifier y|None=>None end,2+snd f).

Theorem classifier_available x : place_ready x -> exists a,classifier x=Some a.
Proof.
  destruct x as [n G p];cbn [place_ready];intros [HC HP];destruct p;try contradiction.
  eexists;reflexivity.
Qed.
Theorem classifier_valid x a : place_checked x -> place_ready x -> classifier x=Some a -> answer_valid a.
Proof.
  destruct x as [n G p];cbn [place_checked place_ready];intros HC HR.
  destruct p;cbn [classifier];intro E;try discriminate;injection E as <-.
  cbn [check] in HC;repeat rewrite andb_true_iff in HC.
  destruct HC as [[[[[[HP HQ] MP] MQ] HE] ES] ET].
  cbn [answer_valid];split;[split;[exact HQ|apply matchesb_correct,MQ]|exact (proj2 (proj2 HR))].
Qed.
Theorem classifier_bounds x a : classifier x=Some a ->
  answer_mass a<=place_mass x /\ answer_rank a<=place_rank x.
Proof.
  destruct x as [n G p];destruct p;cbn [classifier];intro E;try discriminate;injection E as <-.
  cbn [answer_mass answer_rank place_mass place_rank structure_mass certificate_rank maximum fold_right];split;lia.
Qed.
Theorem query_work path x : snd (query path x)<=2+3*(place_mass x+1)^2.
Proof. unfold query;cbn [snd];pose proof (proj1 (locate_bounds path x));lia. Qed.
Theorem query_answer path x a : place_checked x -> place_ready x -> fst (query path x)=Some a ->
  answer_valid a /\ answer_mass a<=place_mass x /\ answer_rank a<=place_rank x.
Proof.
  intros HC HR;unfold query;cbn [fst];destruct (fst (locate path x)) as [y|] eqn:E;[|discriminate].
  intro A;split.
  - apply classifier_valid with (x:=y);[exact (locate_checked path _ _ HC E)|exact (locate_ready path _ _ HR E)|exact A].
  - destruct (classifier_bounds _ _ A);destruct (proj2 (locate_bounds path x) y E);split;lia.
Qed.
Theorem classifier_full_mass x a : classifier x=Some a -> answer_full_mass a<=place_full_mass x.
Proof.
  destruct x as [n G p];destruct p;cbn [classifier];intro E;try discriminate;injection E as <-.
  cbn [answer_full_mass place_full_mass certificate_mass];lia.
Qed.
Theorem query_full_mass path x a : fst (query path x)=Some a ->
  answer_full_mass a+length path<=place_full_mass x.
Proof.
  unfold query;cbn [fst];destruct (fst (locate path x)) as [y|] eqn:E;[|discriminate].
  intro A;pose proof (classifier_full_mass _ _ A);pose proof (locate_full_mass path _ _ E);lia.
Qed.
Theorem query_available path x y : place_ready x -> fst (locate path x)=Some y ->
  exists a,fst (query path x)=Some a.
Proof.
  intros HR E;destruct (classifier_available y (locate_ready path _ _ HR E)) as [a EA].
  exists a;unfold query;cbn [fst];rewrite E;exact EA.
Qed.

End CertificateFocusedClassifier.
Print Assumptions CertificateFocusedClassifier.classifier_valid.
Print Assumptions CertificateFocusedClassifier.query_work.
Print Assumptions CertificateFocusedClassifier.query_answer.
Print Assumptions CertificateFocusedClassifier.query_full_mass.
Print Assumptions CertificateFocusedClassifier.query_available.

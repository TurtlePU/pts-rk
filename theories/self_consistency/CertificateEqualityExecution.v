(** Executable replacement of conversion witnesses, leaving every original
    typing field intact. Work excludes the discarded equality interiors:
    they are never traversed. Conditional profile requirements are explicit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRankBounds
  CertificateStructureMass CertificateRewitnessing CertificateProfileEquality
  PositiveNormalizationReductionProfile NormalOrderEqualityComparison.

Module CertificateEqualityExecution.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRankBounds.CertificateRankBounds
  CertificateStructureMass.CertificateStructureMass CertificateRewitnessing.CertificateRewitnessing
  CertificateProfileEquality.CertificateProfileEquality
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Definition join2 {A B C} (f:A->B->C) (a:option A*nat) (b:option B*nat) : option C*nat :=
  (match fst a,fst b with Some x,Some y=>Some(f x y)|_,_=>None end,3+snd a+snd b).
Definition join3 {A B C D} (f:A->B->C->D) (a:option A*nat) (b:option B*nat) (c:option C*nat) : option D*nat :=
  (match fst a,fst b,fst c with Some x,Some y,Some z=>Some(f x y z)|_,_,_=>None end,5+snd a+snd b+snd c).

Lemma join2_value A B C (f:A->B->C) a b x y :
  fst a=Some x -> fst b=Some y -> fst(join2 f a b)=Some(f x y).
Proof. unfold join2;intros E F;rewrite E,F;reflexivity. Qed.
Lemma join3_value A B C D (f:A->B->C->D) a b c x y z :
  fst a=Some x -> fst b=Some y -> fst c=Some z -> fst(join3 f a b c)=Some(f x y z).
Proof. unfold join3;intros E F G;rewrite E,F,G;reflexivity. Qed.

Fixpoint run {n} fuel (p:Certificate n) : option(Certificate n)*nat :=
  match p with
  |SortRule a=>(Some(SortRule a),1)
  |VariableRule i A=>(Some(VariableRule i A),1)
  |ProductRule A B a b p q=>join2 (ProductRule A B a b) (run fuel p) (run fuel q)
  |AbstractionRule A t B a p q=>join2 (AbstractionRule A t B a) (run fuel p) (run fuel q)
  |ApplicationRule t u A B p q=>join2 (ApplicationRule t u A B) (run fuel p) (run fuel q)
  |ConversionRule t A B a p q _=>join3 (ConversionRule t A B a) (run fuel p) (run fuel q)
      (NormalOrderEqualityComparison.compare fuel A B)
  end.

Theorem run_sound n (p:Certificate n) : forall fuel q,
  fst(run fuel p)=Some q -> same_typing n p q.
Proof.
  induction p as[n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|n t A B a p IHp q IHq e];
    intros fuel v E;cbn [run] in E.
  - injection E as <-;constructor.
  - injection E as <-;constructor.
  - unfold join2 in E;destruct(run fuel p)as[[p'|]c]eqn:P,
      (run fuel q)as[[q'|]d]eqn:Q;cbn [fst] in E;try discriminate.
    injection E as <-;constructor;[apply(IHp fuel)|apply(IHq fuel)];[rewrite P|rewrite Q];reflexivity.
  - unfold join2 in E;destruct(run fuel p)as[[p'|]c]eqn:P,
      (run fuel q)as[[q'|]d]eqn:Q;cbn [fst] in E;try discriminate.
    injection E as <-;constructor;[apply(IHp fuel)|apply(IHq fuel)];[rewrite P|rewrite Q];reflexivity.
  - unfold join2 in E;destruct(run fuel p)as[[p'|]c]eqn:P,
      (run fuel q)as[[q'|]d]eqn:Q;cbn [fst] in E;try discriminate.
    injection E as <-;constructor;[apply(IHp fuel)|apply(IHq fuel)];[rewrite P|rewrite Q];reflexivity.
  - unfold join3 in E;destruct(run fuel p)as[[p'|]c]eqn:P,
      (run fuel q)as[[q'|]d]eqn:Q,
      (NormalOrderEqualityComparison.compare fuel A B)as[[f|]k]eqn:F;
      cbn [fst] in E;try discriminate.
    injection E as <-;constructor.
    + apply(IHp fuel);rewrite P;reflexivity.
    + apply(IHq fuel);rewrite Q;reflexivity.
    + apply(NormalOrderEqualityComparison.compare_sound _ fuel);rewrite F;reflexivity.
Qed.

Fixpoint requirements {n}(p:Certificate n)H K R : Prop :=
  match p with
  |SortRule _|VariableRule _ _=>True
  |ProductRule _ _ _ _ p q|AbstractionRule _ _ _ _ p q|ApplicationRule _ _ _ _ p q=>
    requirements p H K R /\ requirements q H K R
  |ConversionRule _ A B _ p q _=>requirements p H K R /\ requirements q H K R /\
    def_equiv nat _ A B /\ Profile A H K /\ Profile B H K /\
    maxRankLiteral A<=R /\ maxRankLiteral B<=R
  end.

Definition work_bound H K R N S := S*(5+NormalOrderEqualityComparison.work_bound H K R N).

Theorem run_complete n (p:Certificate n) : forall H K R N,
  requirements p H K R -> certificate_rank p<=R -> n+structure_mass p<=N ->
  exists q, fst(run H p)=Some q /\ certificate_rank q<=R /\
    equality_bound q (equality_cap H K) /\ snd(run H p)<=work_bound H K R N (structure_mass p).
Proof.
  induction p as[n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|n t A B a p IHp q IHq e];
    intros H K R N HQ HR HN;
    cbn [requirements] in HQ;cbn [certificate_rank maximum List.fold_right] in HR;
    cbn [structure_mass] in HN.
  - exists(SortRule a);cbn [run fst snd certificate_rank equality_bound structure_mass];
      unfold work_bound;repeat split;try reflexivity;lia.
  - exists(VariableRule i A);cbn [run fst snd certificate_rank equality_bound structure_mass];
      unfold work_bound;repeat split;try reflexivity;nia.
  - destruct HQ as[HP HQ].
    destruct(IHp H K R N HP ltac:(lia) ltac:(lia))as[p'[EP[RP[BP WP]]]],
      (IHq H K R N HQ ltac:(lia) ltac:(lia))as[q'[EQ[RQ[BQ WQ]]]].
    exists(ProductRule A B a b p' q');split;[cbn [run];apply join2_value;assumption|].
    split;[cbn [certificate_rank maximum List.fold_right];lia|].
    split;[exact(conj BP BQ)|].
    clear -WP WQ;cbn [run join2 snd structure_mass];unfold work_bound in *;nia.
  - destruct HQ as[HP HQ].
    destruct(IHp H K R N HP ltac:(lia) ltac:(lia))as[p'[EP[RP[BP WP]]]],
      (IHq H K R N HQ ltac:(lia) ltac:(lia))as[q'[EQ[RQ[BQ WQ]]]].
    exists(AbstractionRule A t B a p' q');split;[cbn [run];apply join2_value;assumption|].
    split;[cbn [certificate_rank maximum List.fold_right];lia|].
    split;[exact(conj BP BQ)|].
    clear -WP WQ;cbn [run join2 snd structure_mass];unfold work_bound in *;nia.
  - destruct HQ as[HP HQ].
    destruct(IHp H K R N HP ltac:(lia) ltac:(lia))as[p'[EP[RP[BP WP]]]],
      (IHq H K R N HQ ltac:(lia) ltac:(lia))as[q'[EQ[RQ[BQ WQ]]]].
    exists(ApplicationRule t u A B p' q');split;[cbn [run];apply join2_value;assumption|].
    split;[cbn [certificate_rank maximum List.fold_right];lia|].
    split;[exact(conj BP BQ)|].
    clear -WP WQ;cbn [run join2 snd structure_mass];unfold work_bound in *;nia.
  - destruct HQ as[HP[HQ[EC[PA[PB[RA RB]]]]]].
    destruct(IHp H K R N HP ltac:(lia) ltac:(lia))as[p'[EP[RP[BP WP]]]],
      (IHq H K R N HQ ltac:(lia) ltac:(lia))as[q'[EQ[RQ[BQ WQ]]]].
    destruct(NormalOrderEqualityComparison.compare_profile _ H K R A B EC PA PB RA RB)
      as[f[EF[WF[MF[RF CF]]]]].
    assert(CF':snd(NormalOrderEqualityComparison.compare H A B)<=
      NormalOrderEqualityComparison.work_bound H K R N).
    { eapply Nat.le_trans;[exact CF|];unfold NormalOrderEqualityComparison.work_bound;nia. }
    exists(ConversionRule t A B a p' q' f);split;[cbn [run];apply join3_value;assumption|].
    split;[cbn [certificate_rank maximum List.fold_right];lia|].
    split;[exact(conj BP (conj BQ MF))|].
    clear -WP WQ CF';cbn [run join3 snd structure_mass];unfold work_bound in *;nia.
Qed.

End CertificateEqualityExecution.
Print Assumptions CertificateEqualityExecution.run_sound.
Print Assumptions CertificateEqualityExecution.run_complete.

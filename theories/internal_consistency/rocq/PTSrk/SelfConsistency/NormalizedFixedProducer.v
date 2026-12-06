(** A syntax-directed auxiliary producer using the unchanged strong worker
    at one fixed stage. Its execution reads no auxiliary typing derivation.
    Admission follows from raw syntax and context lookup grade bounds. The
    original six-rule producer/checker are unchanged. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank SortBounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationReadback NormalizationReadbackScripts
  PositiveNormalizationCertificateUniqueness NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedStrongAdmission NormalizedSyntaxBounds.

Module NormalizedFixedProducer.
Import RankEstimate
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  PositiveNormalizationCertificateUniqueness.PositiveNormalizationCertificateUniqueness
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedStrongAdmission.NormalizedStrongAdmission
  NormalizedSyntaxBounds.NormalizedSyntaxBounds.

Fixpoint produce stage {n} (t : Term nat n) : option NCert :=
  match t with
  | 𝓤 _ => Some (NAtomic ASort)
  | var _ => Some (NAtomic AVar)
  | Π A B => match produce stage A,produce stage B with
      Some a,Some b=>Some (NAtomic (AProduct a b))|_,_=>None end
  | lam A b => match produce stage A,produce stage b with
      Some a,Some c=>Some (NLambda a c)|_,_=>None end
  | app f u => match produce stage f,produce stage u with
      Some df,Some du=>apply_at stage _ df f u du|_,_=>None end
  end.

Theorem producer_admission stage : forall n (G : Ctx nat n) t T, typ G t T ->
  forall R, ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
  R+nodes t<=stage -> exists d,produce stage t=Some d /\ checkN t d=true.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G -> True) /\
    (forall n (G : Ctx nat n) t T,typ G t T ->
      forall R,ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
      R+nodes t<=stage -> exists d,produce stage t=Some d /\ checkN t d=true)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros; exists (NAtomic ASort); split; reflexivity.
    - intros; exists (NAtomic AVar); split; reflexivity.
    - intros n G Ann B A da a b PA IHA HR PB IHB R HG HCG HL HS.
      cbn [maxRankLiteral nodes] in HL,HS.
      destruct (IHA R HG HCG ltac:(lia) ltac:(lia)) as [dAnn [EAnn CAnn]].
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      destruct (NormalizedTypeReduction.NormalizedTypeReduction.readback_preserves
        _ _ _ _ _ _ PA HR) as [PAN].
      pose proof (sort_grade _ _ _ _ _ PA HG ltac:(lia)) as Ha.
      assert (HG' : ContextLiterals (G & A) (R+nodes Ann)).
      { split; [eapply context_literals_mono; [exact HG|lia]|lia]. }
      assert (HCG' : ContextGrades (G & A) (R+nodes Ann)).
      { apply context_grades_extend with (a:=a); try assumption.
        eapply context_grades_mono; [exact HCG|lia]. }
      destruct (IHB (R+nodes Ann) HG' HCG' ltac:(lia) ltac:(lia)) as [dB [EB CB]].
      exists (NAtomic (AProduct dAnn dB)); split.
      + cbn [produce]; now rewrite EAnn,EB.
      + change (checkN Ann dAnn && checkN B dB=true); now rewrite CAnn,CB.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT R HG HCG HL HS.
      cbn [maxRankLiteral nodes] in HL,HS.
      destruct (IHAnn R HG HCG ltac:(lia) ltac:(lia)) as [dAnn [EAnn CAnn]].
      pose proof (readback_literals _ _ _ _ HR) as HLA.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      pose proof (sort_grade _ _ _ _ _ PAnn HG ltac:(lia)) as Ha.
      assert (HG' : ContextLiterals (G & A) (R+nodes Ann)).
      { split; [eapply context_literals_mono; [exact HG|lia]|lia]. }
      assert (HCG' : ContextGrades (G & A) (R+nodes Ann)).
      { apply context_grades_extend with (a:=a); try assumption.
        eapply context_grades_mono; [exact HCG|lia]. }
      destruct (IHT (R+nodes Ann) HG' HCG' ltac:(lia) ltac:(lia)) as [dt [Et Ct]].
      exists (NLambda dAnn dt); split.
      + cbn [produce]; now rewrite EAnn,Et.
      + change (checkN Ann dAnn && checkN t dt=true); now rewrite CAnn,Ct.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        R HG HCG HL HS.
      cbn [maxRankLiteral nodes] in HL,HS.
      destruct (IHF R HG HCG ltac:(lia) ltac:(lia)) as [df [Ef Cf]],
        (IHU R HG HCG ltac:(lia) ltac:(lia)) as [du' [Eu Cu]].
      pose proof (application_grades _ _ _ _ _ _ _ _ PF PA PB HG HCG ltac:(lia)) as Hab.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose (PP := typ_product G A B A (quote A) a b PA
        (proj2 (quote_normal _ _ HA)) PB).
      destruct (apply_at_succeeds stage n G f u A B df du' (Nat.max (S a) b)
        ltac:(lia) (context_of_typ PF) PF PU PP Cf Cu) as [d [E Cd]].
      exists d; split; [cbn [produce]; now rewrite Ef,Eu|exact Cd].
  }
  exact (proj2 H).
Qed.

Corollary canonical_output stage n (G : Ctx nat n) t T (P : typ G t T) R d :
  ContextLiterals G R -> ContextGrades G R -> maxRankLiteral t<=R ->
  R+nodes t<=stage -> checkN t d=true -> produce stage t=Some d.
Proof.
  intros HG HCG HL HS CD.
  destruct (producer_admission stage _ _ _ _ P R HG HCG HL HS) as [e [E CE]].
  pose proof (proj1 accepted_certificates_unique e n t d CE CD) as EQ; now subst e.
Qed.

End NormalizedFixedProducer.
Print Assumptions NormalizedFixedProducer.produce.
Print Assumptions NormalizedFixedProducer.producer_admission.
Print Assumptions NormalizedFixedProducer.canonical_output.

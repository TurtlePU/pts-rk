(** Completeness of the finite rule presentation for every existing auxiliary
    derivation and every successful weak readback. Finite support is constructed;
    its original-source resource bound is not assumed or asserted here. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  PositiveNormalizationCertificates PositiveNormalizationReadback NormalizedTypeJudgments
  NormalizedHornRules FiniteHornClosure FiniteHornExecution FiniteHornTables.
Module NormalizedHornCoverage.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizedHornRules.NormalizedHornRules.
Import ListNotations.

Inductive derivable (allowed:instance->Prop) : fact->Prop:=
| use_instance i : allowed i -> valid i=true -> derivable_list allowed (inputs i) -> derivable allowed (output i)
with derivable_list (allowed:instance->Prop) : list fact->Prop:=
| empty_list : derivable_list allowed []
| add_list j js : derivable allowed j -> derivable_list allowed js -> derivable_list allowed (j::js).
Scheme derivation_induction:=Induction for derivable Sort Prop
with list_induction:=Induction for derivable_list Sort Prop.
Combined Scheme mutual_induction from derivation_induction,list_induction.

Lemma monotone P Q : (forall i,P i->Q i) ->
  (forall j,derivable P j->derivable Q j) /\
  (forall js,derivable_list P js->derivable_list Q js).
Proof. intro H;apply mutual_induction;intros;constructor;auto. Qed.

Definition all_instances (_:instance):=True.
Theorem readback_coverage :
  (forall d n (t v:Term nat n),readN t d=Some v -> derivable all_instances (ReadNormal t d v)) /\
  (forall d n (t v:Term nat n),readA t d=Some v -> derivable all_instances (ReadAtomic t d v)) /\
  (forall w:WCert,True).
Proof.
  apply certificates_induction.
  - intros a IH n t v E;apply (use_instance _ (NormalAtomic t a v));[exact I|reflexivity|].
    constructor;[apply IH,E|constructor].
  - intros da IHA db IHB n t v E;destruct t;try discriminate;cbn [readN] in E.
    destruct (readN t1 da) as [A|] eqn:EA;[|discriminate].
    destruct (readN t2 db) as [b|] eqn:EB;[|discriminate];injection E as <-.
    apply (use_instance _ (NormalLambda t1 t2 A b da db));[exact I|reflexivity|].
    constructor;[apply IHA,EA|constructor;[apply IHB,EB|constructor]].
  - intros w _ q IH n t v E;cbn [readN] in E.
    destruct (witness_target t w) as [u|] eqn:EU;[|discriminate].
    apply (use_instance _ (NormalExpand t w q u v));[exact I| |].
    + cbn [valid];rewrite EU;apply term_eqb_correct;reflexivity.
    + constructor;[apply IH,E|constructor].
  - intros n t v E;destruct t;try discriminate;injection E as <-.
    apply (use_instance _ (AtomicSort n n0));[exact I|reflexivity|constructor].
  - intros n t v E;destruct t;try discriminate;injection E as <-.
    apply (use_instance _ (AtomicVariable n f));[exact I|reflexivity|constructor].
  - intros da IHA db IHB n t v E;destruct t;try discriminate;cbn [readA] in E.
    destruct (readN t1 da) as [A|] eqn:EA;[|discriminate].
    destruct (readN t2 db) as [B|] eqn:EB;[|discriminate];injection E as <-.
    apply (use_instance _ (AtomicProduct t1 t2 A B da db));[exact I|reflexivity|].
    constructor;[apply IHA,EA|constructor;[apply IHB,EB|constructor]].
  - intros df IHF du IHU n t v E;destruct t;try discriminate;cbn [readA] in E.
    destruct (readA t1 df) as [f|] eqn:EF;[|discriminate].
    destruct (readN t2 du) as [u|] eqn:EU;[|discriminate];injection E as <-.
    apply (use_instance _ (AtomicApplication t1 t2 f u df du));[exact I|reflexivity|].
    constructor;[apply IHF,EF|constructor;[apply IHU,EU|constructor]].
  - intros;exact I.
  - intros;exact I.
Qed.

Theorem typing_coverage :
  (forall n (G:Ctx nat n),NormalizedTypeJudgments.wf G -> derivable all_instances (context G)) /\
  (forall n (G:Ctx nat n) t T,NormalizedTypeJudgments.typ G t T ->
    derivable all_instances (typing G t T)).
Proof.
  apply NormalizedTypeJudgments.judgment_induction.
  - apply (use_instance _ HEmpty);[exact I|reflexivity|constructor].
  - intros n G A a PA IH HN;apply (use_instance _ (HExtend G A a));[exact I|exact HN|].
    constructor;[exact IH|constructor].
  - intros n G i W IH;apply (use_instance _ (HSort G i));[exact I|reflexivity|].
    constructor;[exact IH|constructor].
  - intros n G i W IH;apply (use_instance _ (HVariable G i));[exact I|reflexivity|].
    constructor;[exact IH|constructor].
  - intros n G Ann B A da a b PA IHA HR PB IHB.
    apply (use_instance _ (HProduct G Ann B A da a b));[exact I|reflexivity|].
    constructor;[exact IHA|constructor;[eapply (proj1 readback_coverage);exact HR|]].
    constructor;[exact IHB|constructor].
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT.
    apply (use_instance _ (HLambda G Ann t A B da a b));[exact I|exact HNB|].
    constructor;[exact IHAnn|constructor;[eapply (proj1 readback_coverage);exact HR|]].
    constructor;[exact IHA|constructor;[exact IHB|constructor;[exact IHT|constructor]]].
  - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC.
    apply (use_instance _ (HApplication G f u A B C du U a b dc));[exact I|exact HNC|].
    constructor;[exact IHF|constructor;[exact IHU|constructor;[exact IHUN|constructor;[exact IHA|]]]].
    constructor;[exact IHB|constructor;[exact IHC|constructor;
      [eapply (proj1 readback_coverage);exact HR|constructor;
      [eapply (proj1 readback_coverage);exact EC|constructor]]]].
Qed.

Theorem finite_support P :
  (forall j,derivable P j->exists rs,derivable (fun i=>In i rs) j) /\
  (forall js,derivable_list P js->exists rs,derivable_list (fun i=>In i rs) js).
Proof.
  apply mutual_induction.
  - intros i HI HV HD [rs HR];exists (i::rs);constructor;[left;reflexivity|exact HV|].
    eapply (proj2 (monotone _ _ (fun j Hj=>or_intror Hj)));exact HR.
  - exists [];constructor.
  - intros j js HJ [rs HR] HS [ss HT];exists (rs++ss);constructor.
    + assert (HI:forall i,In i rs->In i (rs++ss)) by (intros i Hi;apply in_or_app;left;exact Hi).
      exact (proj1 (monotone _ _ HI) _ HR).
    + assert (HI:forall i,In i ss->In i (rs++ss)) by (intros i Hi;apply in_or_app;right;exact Hi).
      exact (proj2 (monotone _ _ HI) _ HT).
Qed.

Theorem ground_coverage rs :
  (forall j,derivable (fun i=>In i rs) j -> FiniteHornClosure.derived (program rs) (label j)) /\
  (forall js,derivable_list (fun i=>In i rs) js ->
    Forall (fun j=>FiniteHornClosure.derived (program rs) (label j)) js).
Proof.
  apply mutual_induction.
  - intros i HI HV HD IH;apply (FiniteHornClosure.by_rule _ (ground i)).
    + unfold program;apply in_map,filter_In;auto.
    + cbn [ground FiniteHornClosure.premises];intros x HX.
      apply in_map_iff in HX as [j [<- HJ]];apply (proj1 (Forall_forall _ _) IH),HJ.
  - constructor.
  - intros;constructor;assumption.
Qed.
Corollary table_complete rs j : derivable (fun i=>In i rs) j ->
  FiniteHornTables.accepts (program rs)
    (FiniteHornTables.encode_table (fst (FiniteHornExecution.run (program rs)))) (label j)=true.
Proof. intro H;apply FiniteHornTables.emitted_exact,(proj1 (ground_coverage rs)),H. Qed.
Corollary native_typing_table n (G:Ctx nat n) t T : NormalizedTypeJudgments.typ G t T ->
  exists rs,FiniteHornTables.accepts (program rs)
    (FiniteHornTables.encode_table (fst (FiniteHornExecution.run (program rs)))) (label (typing G t T))=true.
Proof.
  intro P;destruct (proj1 (finite_support _) _ (proj2 typing_coverage _ _ _ _ P)) as [rs HR].
  exists rs;apply table_complete,HR.
Qed.
End NormalizedHornCoverage.
Print Assumptions NormalizedHornCoverage.readback_coverage.
Print Assumptions NormalizedHornCoverage.typing_coverage.
Print Assumptions NormalizedHornCoverage.finite_support.
Print Assumptions NormalizedHornCoverage.ground_coverage.
Print Assumptions NormalizedHornCoverage.native_typing_table.

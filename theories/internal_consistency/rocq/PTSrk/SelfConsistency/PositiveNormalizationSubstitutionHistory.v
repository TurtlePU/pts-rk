(** Complete external histories of the ACTUAL stage-zero partial substitution
    worker. Histories contain branch data and recursively obtained outcomes,
    including shape failures and the rejected normal-head application. They
    contain no input/output checking or truth fields. Matched binary clauses
    record both pure child computations; this is not a runtime cost model.

    All terms use original annotated scoped syntax. The final safety results
    derive accepted traces at the literal substituted term from an accepted
    replacement and a successful history, which itself implies source checking.
    Native realization and history admission
    are separate obligations. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationPartialSoundness
  PositiveNormalizationTraceAgreement.

Module PositiveNormalizationSubstitutionHistory.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.
Import PositiveNormalizationStratified.PositiveNormalizationStratified.
Import PositiveNormalizationPartialSoundness.PositiveNormalizationPartialSoundness.
Import PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement.

Definition is_sort {n} (t:Term nat n) := match t with 𝓤 _=>true|_=>false end.
Definition is_variable {n} (t:Term nat n) := match t with var _=>true|_=>false end.
Definition is_product {n} (t:Term nat n) := match t with Π _ _=>true|_=>false end.
Definition is_lambda {n} (t:Term nat n) := match t with lam _ _=>true|_=>false end.
Definition is_application {n} (t:Term nat n) := match t with app _ _=>true|_=>false end.
Definition is_beta {n} (t:Term nat n) :=
  match t with app (lam _ _) _=>true|_=>false end.

Definition pair_result {A B D} (f:A->B->D) (a:option A) (b:option B) : option D :=
  match a,b with Some a,Some b=>Some(f a b)|_,_=>None end.

Inductive TargetHistory : forall n, Term nat n -> WCert -> option(Term nat n) -> Prop :=
| THBeta n A b u da du :
    TargetHistory n (app(lam A b)u) (WBeta da du) (Some(subst b u))
| THBetaMismatch n t da du : is_beta t=false ->
    TargetHistory n t (WBeta da du) None
| THFunction n f u w out : TargetHistory n f w out ->
    TargetHistory n (app f u) (WFunction w) (option_map(fun v=>app v u)out)
| THFunctionMismatch n t w : is_application t=false ->
    TargetHistory n t (WFunction w) None.

Theorem target_history_sound n t w out :
  TargetHistory n t w out -> witness_target t w=out.
Proof.
  intro H;induction H;cbn[witness_target];auto.
  - destruct t;try reflexivity. destruct t1;try reflexivity;discriminate.
  - now rewrite IHTargetHistory.
  - destruct t;try reflexivity;discriminate.
Qed.
Theorem target_history_complete w : forall n t,
  TargetHistory n t w (witness_target t w).
Proof.
  induction w as[da du|w IH];intros n t.
  - destruct t;cbn[witness_target];try(apply THBetaMismatch;reflexivity).
    destruct t1;try(apply THBetaMismatch;reflexivity). apply THBeta.
  - destruct t;cbn[witness_target];try(apply THFunctionMismatch;reflexivity).
    apply THFunction;apply IH.
Qed.
Corollary target_history_iff n t w out :
  TargetHistory n t w out <-> witness_target t w=out.
Proof. split;[apply target_history_sound|intro H;rewrite <-H;apply target_history_complete]. Qed.

Inductive NH : forall m n, NCert -> Term nat(S m+n) -> Term nat n -> NCert -> option NCert -> Prop :=
| HNAtomic m n a t u du out : AH m n a t u du out ->
    NH m n (NAtomic a) t u du (option_map forget_atomic out)
| HNLambda m n A b da db u du oa ob :
    NH m n da A u du oa -> NH (S m) n db b u du ob ->
    NH m n (NLambda da db) (lam A b) u du (pair_result NLambda oa ob)
| HNLambdaMismatch m n t da db u du : is_lambda t=false ->
    NH m n (NLambda da db) t u du None
| HNExpand m n t v w q u du ow oq :
    TargetHistory (S m+n) t w (Some v) ->
    WH m n w t u du ow -> NH m n q v u du oq ->
    NH m n (NExpand w q) t u du (pair_result NExpand ow oq)
| HNExpandNoTarget m n t w q u du : TargetHistory (S m+n) t w None ->
    NH m n (NExpand w q) t u du None
with AH : forall m n, ACert -> Term nat(S m+n) -> Term nat n -> NCert -> option atomic_or_normal -> Prop :=
| HASort m n s u du : AH m n ASort (𝓤 s) u du (Some(inl ASort))
| HASortMismatch m n t u du : is_sort t=false -> AH m n ASort t u du None
| HAVarUnselected m n i j u du : cut_variable m n i=Some j ->
    AH m n AVar (var i) u du (Some(inl AVar))
| HAVarSelected m n i u du : cut_variable m n i=None ->
    AH m n AVar (var i) u du (Some(inr du))
| HAVarMismatch m n t u du : is_variable t=false -> AH m n AVar t u du None
| HAProduct m n A B da db u du oa ob :
    NH m n da A u du oa -> NH (S m) n db B u du ob ->
    AH m n (AProduct da db) (Π A B) u du (pair_result(fun a b=>inl(AProduct a b))oa ob)
| HAProductMismatch m n t da db u du : is_product t=false ->
    AH m n (AProduct da db) t u du None
| HAApplicationNeutral m n f x df dx u du a q :
    AH m n df f u du (Some(inl a)) -> NH m n dx x u du (Some q) ->
    AH m n (AApplication df dx) (app f x) u du
      (Some(inl(AApplication a q)))
| HAApplicationRejected m n f x df dx u du q qx :
    AH m n df f u du (Some(inr q)) -> NH m n dx x u du (Some qx) ->
    AH m n (AApplication df dx) (app f x) u du None
| HAApplicationArgumentFailure m n f x df dx u du h :
    AH m n df f u du (Some h) -> NH m n dx x u du None ->
    AH m n (AApplication df dx) (app f x) u du None
| HAApplicationHeadFailure m n f x df dx u du :
    AH m n df f u du None -> AH m n (AApplication df dx) (app f x) u du None
| HAApplicationMismatch m n t df dx u du : is_application t=false ->
    AH m n (AApplication df dx) t u du None
with WH : forall m n, WCert -> Term nat(S m+n) -> Term nat n -> NCert -> option WCert -> Prop :=
| HWBeta m n A b x da dx u du oa ox :
    NH m n da A u du oa -> NH m n dx x u du ox ->
    WH m n (WBeta da dx) (app(lam A b)x) u du (pair_result WBeta oa ox)
| HWBetaMismatch m n t da dx u du : is_beta t=false ->
    WH m n (WBeta da dx) t u du None
| HWFunction m n f x w u du out : WH m n w f u du out ->
    WH m n (WFunction w) (app f x) u du (option_map WFunction out)
| HWFunctionMismatch m n t w u du : is_application t=false ->
    WH m n (WFunction w) t u du None.

Scheme nh_induction := Induction for NH Sort Prop
with ah_induction := Induction for AH Sort Prop
with wh_induction := Induction for WH Sort Prop.
Combined Scheme histories_induction from nh_induction,ah_induction,wh_induction.

Theorem histories_sound :
  (forall m n d t u du out, NH m n d t u du out -> subN_with reject_app d t u du=out) /\
  (forall m n d t u du out, AH m n d t u du out -> subA_with reject_app d t u du=out) /\
  (forall m n d t u du out, WH m n d t u du out -> subW_with reject_app d t u du=out).
Proof.
  apply histories_induction;intros;cbn[subN_with subA_with subW_with].
  all:try match goal with
    | H:TargetHistory _ _ _ _|-_=>rewrite(target_history_sound _ _ _ _ H)
    end.
  all:repeat match goal with H:subN_with _ _ _ _ _=_|-_=>rewrite H
    |H:subA_with _ _ _ _ _=_|-_=>rewrite H
    |H:subW_with _ _ _ _ _=_|-_=>rewrite H end.
  all:try reflexivity.
  all:try match goal with E:cut_variable _ _ _=_|-_=>now rewrite E end.
  - destruct t;try reflexivity;discriminate.
  - destruct t;try reflexivity;discriminate.
  - destruct t;try reflexivity;discriminate.
  - destruct t;try reflexivity;discriminate.
  - destruct h;reflexivity.
  - destruct t;try reflexivity;discriminate.
  - destruct t;try reflexivity. destruct t1;try reflexivity;discriminate.
  - destruct t;try reflexivity;discriminate.
Qed.

Theorem histories_complete :
  (forall d m n t u du, NH m n d t u du (subN_with reject_app d t u du)) /\
  (forall d m n t u du, AH m n d t u du (subA_with reject_app d t u du)) /\
  (forall d m n t u du, WH m n d t u du (subW_with reject_app d t u du)).
Proof.
  apply certificates_induction.
  - intros a IH m n t u du. apply HNAtomic;apply IH.
  - intros da IHA db IHB m n t u du;destruct t;cbn[subN_with].
    all:try(apply HNLambdaMismatch;reflexivity).
    apply HNLambda;[apply IHA|apply IHB].
  - intros w IHW q IHQ m n t u du;cbn[subN_with].
    pose proof(target_history_complete w _ t)as HT.
    destruct(witness_target t w)as[v|]eqn:ET.
    + eapply HNExpand;[exact HT|apply IHW|apply IHQ].
    + now apply HNExpandNoTarget.
  - intros m n t u du;destruct t;cbn[subA_with].
    all:try(apply HASortMismatch;reflexivity). apply HASort.
  - intros m n t u du;destruct t;cbn[subA_with].
    all:try(apply HAVarMismatch;reflexivity).
    destruct(cut_variable m n f)as[j|]eqn:E.
    + eapply HAVarUnselected;exact E.
    + now apply HAVarSelected.
  - intros da IHA db IHB m n t u du;destruct t;cbn[subA_with].
    all:try(apply HAProductMismatch;reflexivity).
    apply HAProduct;[apply IHA|apply IHB].
  - intros df IHF dx IHX m n t u du;destruct t;cbn[subA_with].
    all:try(apply HAApplicationMismatch;reflexivity).
    pose proof(IHF m n t1 u du)as HF.
    pose proof(IHX m n t2 u du)as HX.
    destruct(subA_with reject_app df t1 u du)as[[a|q]|]eqn:EF.
    + destruct(subN_with reject_app dx t2 u du)as[x|]eqn:EX.
      * now apply HAApplicationNeutral.
      * eapply HAApplicationArgumentFailure;[exact HF|exact HX].
    + destruct(subN_with reject_app dx t2 u du)as[x|]eqn:EX.
      * eapply HAApplicationRejected;[exact HF|exact HX].
      * eapply HAApplicationArgumentFailure;[exact HF|exact HX].
    + now apply HAApplicationHeadFailure.
  - intros da IHA dx IHX m n t u du;destruct t;cbn[subW_with].
    all:try(apply HWBetaMismatch;reflexivity).
    destruct t1;cbn[subW_with];try(apply HWBetaMismatch;reflexivity).
    apply HWBeta;[apply IHA|apply IHX].
  - intros w IH m n t u du;destruct t;cbn[subW_with].
    all:try(apply HWFunctionMismatch;reflexivity). apply HWFunction;apply IH.
Qed.

Corollary nh_iff m n d t u du out :
  NH m n d t u du out <-> substitute_at 0 m n d t u du=out.
Proof.
  split;[apply histories_sound|intro H;rewrite <-H;apply histories_complete].
Qed.
Corollary ah_iff m n d t u du out :
  AH m n d t u du out <-> subA_with reject_app d t u du=out.
Proof. split;[apply histories_sound|intro H;rewrite <-H;apply histories_complete]. Qed.
Corollary wh_iff m n d t u du out :
  WH m n d t u du out <-> subW_with reject_app d t u du=out.
Proof. split;[apply histories_sound|intro H;rewrite <-H;apply histories_complete]. Qed.

(** Successful execution itself checks every required SOURCE shape and child.
    The replacement certificate may be invalid; its check is not needed here. *)
Theorem source_success_checked :
  (forall m n d t u du out, NH m n d t u du out ->
    out<>None -> checkN t d=true) /\
  (forall m n d t u du out, AH m n d t u du out ->
    out<>None -> checkA t d=true) /\
  (forall m n d t u du out, WH m n d t u du out ->
    out<>None -> checkW t d=true).
Proof.
  apply histories_induction;intros;
    repeat match goal with o:option _|-_=>destruct o end;
    cbn[pair_result option_map]in *;try contradiction;
    cbn[checkN checkA checkW];try reflexivity.
  all:try match goal with H:TargetHistory _ _ _ _|-_=>
    rewrite(target_history_sound _ _ _ _ H)end.
  all:repeat match goal with H:Some _<>None -> _|-_=>
    specialize(H ltac:(discriminate))end.
  all:try assumption.
  all:apply andb_true_iff;auto.
Qed.

Corollary successful_nh_source m n d t u du out :
  NH m n d t u du (Some out) -> checkN t d=true.
Proof. intro H;exact(proj1 source_success_checked _ _ _ _ _ _ _ H ltac:(discriminate)). Qed.
Corollary successful_ah_source m n d t u du out :
  AH m n d t u du (Some out) -> checkA t d=true.
Proof. intro H;exact(proj1(proj2 source_success_checked) _ _ _ _ _ _ _ H ltac:(discriminate)). Qed.
Corollary successful_wh_source m n d t u du out :
  WH m n d t u du (Some out) -> checkW t d=true.
Proof. intro H;exact(proj2(proj2 source_success_checked) _ _ _ _ _ _ _ H ltac:(discriminate)). Qed.

Theorem successful_nh_trace m n d t u du out :
  NH m n d t u du (Some out) -> checkN u du=true ->
  NTrace (m+n) (t ◁ᵢ u) out true.
Proof.
  intros H HU. pose proof(successful_nh_source _ _ _ _ _ _ _ H)as HT.
  apply(proj1 accepted_trace_complete).
  exact(substitute_at_safe 0 d m n t u du out HT HU (proj1(nh_iff _ _ _ _ _ _ _)H)).
Qed.
Theorem successful_ah_trace m n d t u du out :
  AH m n d t u du (Some out) -> checkN u du=true ->
  match out with
  |inl a=>ATrace (m+n) (t ◁ᵢ u) a true
  |inr q=>NTrace (m+n) (t ◁ᵢ u) q true end.
Proof.
  intros H HU. pose proof(successful_ah_source _ _ _ _ _ _ _ H)as HT.
  pose proof(proj1(proj2(substitution_with_safe reject_app reject_app_safe))
    d m n t u du out HT HU (proj1(ah_iff _ _ _ _ _ _ _)H))as HS.
  destruct out;[apply(proj1(proj2 accepted_trace_complete))|apply(proj1 accepted_trace_complete)];exact HS.
Qed.
Theorem successful_wh_trace m n w t u du out :
  WH m n w t u du (Some out) -> checkN u du=true ->
  exists v, WTrace (m+n) (t ◁ᵢ u) out v true /\
    witness_target (t ◁ᵢ u) out=option_map(fun x=>x ◁ᵢ u)(witness_target t w).
Proof.
  intros H HU. pose proof(successful_wh_source _ _ _ _ _ _ _ H)as HT.
  pose proof(proj1(wh_iff _ _ _ _ _ _ _)H)as HO.
  pose proof(proj2(proj2(substitution_with_safe reject_app reject_app_safe))
    w m n t u du out HT HU HO)as HS.
  destruct(proj2(proj2 accepted_trace_complete)out _ _ HS)as[v HV].
  exists v;split;[exact HV|exact(witness_target_sub_with reject_app w m n t u du out HO)].
Qed.

End PositiveNormalizationSubstitutionHistory.
Print Assumptions PositiveNormalizationSubstitutionHistory.histories_sound.
Print Assumptions PositiveNormalizationSubstitutionHistory.histories_complete.
Print Assumptions PositiveNormalizationSubstitutionHistory.nh_iff.
Print Assumptions PositiveNormalizationSubstitutionHistory.source_success_checked.
Print Assumptions PositiveNormalizationSubstitutionHistory.successful_nh_trace.
Print Assumptions PositiveNormalizationSubstitutionHistory.successful_ah_trace.
Print Assumptions PositiveNormalizationSubstitutionHistory.successful_wh_trace.

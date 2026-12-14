(** The original eager workers with measured field construction.
    Their option results and literal histories agree, for every input and
    every failure branch, with the existing unaugmented instrumentation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationExecutionTrace PositiveNormalizationExecution
  PositiveNormalizationSyntaxBounds StructuralSerializationExecution
  CertificateSerializationExecution SerializationAccounting SerializedNormalizationFrames.
Module SerializedNormalizationExecution.
Import ListNotations PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  StructuralSerializationExecution.StructuralSerializationExecution
  CertificateSerializationExecution.CertificateSerializationExecution
  SerializationAccounting.SerializationAccounting
  SerializedNormalizationFrames.SerializedNormalizationFrames.
Fixpoint subN_run_with stage (ap:AppRun) (d:NCert) {m n}
  (t:Term nat(S m+n))(u:Term nat n)(du:NCert) {struct d} : run NCert :=
  let done := normal_frame stage m n d t u du in
  match d with
  | NAtomic a =>
      let x:=subA_run_with stage ap a t u du in
      done(option_map forget_atomic(outcome x))0[child x][]
  | NLambda da db =>
      match t with
      | lam A b =>
          let x:=subN_run_with stage ap da A u du in
          let y:=@subN_run_with stage ap db (S m)n b u du in
          done(pair_out NLambda(outcome x)(outcome y))0[child x;child y][]
      | _=>done None 0[][]
      end
  | NExpand w q =>
      let '(v,c):=witness_target_costed t w in
      let extra:=[optional_run term_run v] in
      match v with
      | None=>done None c[]extra
      | Some v=>
          let x:=subW_run_with stage ap w t u du in
          let y:=subN_run_with stage ap q v u du in
          done(pair_out NExpand(outcome x)(outcome y))c[child x;child y]extra
      end
  end
with subA_run_with stage (ap:AppRun) (d:ACert) {m n}
  (t:Term nat(S m+n))(u:Term nat n)(du:NCert) {struct d} : run atomic_or_normal :=
  let done:=atomic_frame stage m n d t u du in
  match d with
  | ASort=>match t with
      | 𝓤 _=>done(Some(inl ASort))0[][]
      | _=>done None 0[][] end
  | AVar=>match t with
      | var i=>done(Some(match cut_variable m n i with
            |Some _=>inl AVar|None=>inr du end))(S m)[][]
      | _=>done None 0[][] end
  | AProduct da db=>match t with
      | Π A B=>
          let x:=subN_run_with stage ap da A u du in
          let y:=@subN_run_with stage ap db (S m)n B u du in
          done(pair_out(fun a b=>inl(AProduct a b))(outcome x)(outcome y))0[child x;child y][]
      | _=>done None 0[][] end
  | AApplication df dx=>match t with
      | app f x=>
          let h:=subA_run_with stage ap df f u du in
          let a:=subN_run_with stage ap dx x u du in
          match outcome h,outcome a with
          | Some(inl q),Some qx=>done(Some(inl(AApplication q qx)))0[child h;child a][]
          | Some(inr q),Some qx=>
              let '(f',cf):=subst_at_costed m n f u in
              let '(x',cx):=subst_at_costed m n x u in
              let z:=ap (m+n) q f' x' qx in
              done(option_map (@inr ACert NCert)(outcome z))(cf+cx)[child h;child a;child z][]
          | _,_=>done None 0[child h;child a][]
          end
      | _=>done None 0[][] end
  end
with subW_run_with stage (ap:AppRun) (d:WCert) {m n}
  (t:Term nat(S m+n))(u:Term nat n)(du:NCert) {struct d} : run WCert :=
  let done:=step_frame stage m n d t u du in
  match d with
  | WBeta da dx=>match t with
      | app(lam A b)x=>
          let a:=subN_run_with stage ap da A u du in
          let v:=subN_run_with stage ap dx x u du in
          done(pair_out WBeta(outcome a)(outcome v))0[child a;child v][]
      | _=>done None 0[][] end
  | WFunction w=>match t with
      | app f x=>let h:=subW_run_with stage ap w f u du in
          done(option_map WFunction(outcome h))0[child h][]
      | _=>done None 0[][] end
  end.

Definition sub_run stage (ap:AppRun) : SubRun :=
  fun m n d t u du=>@subN_run_with stage ap d m n t u du.
Fixpoint app_run_with stage (sb:SubRun)(df:NCert){n}
  (f u:Term nat n)(du:NCert){struct df}:run NCert :=
  let done:=app_frame stage n df f u du in
  match df with
  | NAtomic a=>done(Some(NAtomic(AApplication a du)))0[][]
  | NLambda da db=>match f with
      | lam A b=>let q:=sb 0 n db b u du in
          done(option_map(fun q=>NExpand(WBeta da du)q)(outcome q))0[child q][]
      | _=>done None 0[][] end
  | NExpand w q=>
      let '(g,c):=witness_target_costed f w in
      let extra:=[optional_run term_run g] in
      match g with
      | None=>done None c[]extra
      | Some g=>let d:=app_run_with stage sb q g u du in
          done(option_map(fun d=>NExpand(WFunction w)d)(outcome d))c[child d]extra
      end
  end.
Definition app_run stage(sb:SubRun):AppRun :=
  fun n d f u du=>@app_run_with stage sb d n f u du.
Definition reject_run : AppRun :=
  fun n d f u du=>app_frame 0 n d f u du None 0[][].
Fixpoint workers_run stage : (AppRun*SubRun)%type :=
  match stage with
  | 0=>(reject_run,sub_run 0 reject_run)
  | S r=>let ap:=app_run (S r)(snd(workers_run r)) in
      (ap,sub_run (S r)ap)
  end.
Definition apply_run stage : AppRun := fst(workers_run stage).
Definition substitute_run stage : SubRun := snd(workers_run stage).



Definition AppRefines (ap bp:AppRun):=forall n d f u du,refined (ap n d f u du) (bp n d f u du).
Definition SubRefines (ap bp:SubRun):=forall m n d t u du,refined (ap m n d t u du) (bp m n d t u du).
Ltac finish_frame :=
  first [apply normal_refined|apply atomic_refined|apply step_refined|apply app_refined];
  repeat match goal with
  | |-Forall2 _ [] []=>constructor
  | |-Forall2 _ (_::_) (_::_)=>constructor end;
  try solve [apply refined_child;eauto];
  try solve [apply optional_measured;intro;apply term_measured].
Theorem sub_refined stage ap bp : AppRefines ap bp ->
  (forall d m n t u du,refined (PositiveNormalizationExecution.subN_run_with stage ap d t u du)
    (@subN_run_with stage bp d m n t u du)) /\
  (forall d m n t u du,refined (PositiveNormalizationExecution.subA_run_with stage ap d t u du)
    (@subA_run_with stage bp d m n t u du)) /\
  (forall d m n t u du,refined (PositiveNormalizationExecution.subW_run_with stage ap d t u du)
    (@subW_run_with stage bp d m n t u du)).
Proof.
  intro HA;apply certificates_induction.
  - intros a IH m n t u du;cbn [subN_run_with PositiveNormalizationExecution.subN_run_with].
    pose proof (IH m n t u du) as H;rewrite (refined_out _ _ _ H);finish_frame.
  - intros da IHA db IHB m n t u du;destruct t;
      cbn [subN_run_with PositiveNormalizationExecution.subN_run_with];try solve [finish_frame].
    pose proof (IHA m n t1 u du) as H1;pose proof (IHB (S m) n t2 u du) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2);finish_frame.
  - intros w IHW q IHQ m n t u du;cbn [subN_run_with PositiveNormalizationExecution.subN_run_with].
    destruct (witness_target_costed t w) as [v c];destruct v;try solve [finish_frame].
    pose proof (IHW m n t u du) as H1;pose proof (IHQ m n t0 u du) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2);finish_frame.
  - intros m n t u du;destruct t;cbn [subA_run_with PositiveNormalizationExecution.subA_run_with];finish_frame.
  - intros m n t u du;destruct t;cbn [subA_run_with PositiveNormalizationExecution.subA_run_with];finish_frame.
  - intros da IHA db IHB m n t u du;destruct t;
      cbn [subA_run_with PositiveNormalizationExecution.subA_run_with];try solve [finish_frame].
    pose proof (IHA m n t1 u du) as H1;pose proof (IHB (S m) n t2 u du) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2);finish_frame.
  - intros df IHF dx IHX m n t u du;destruct t;
      cbn [subA_run_with PositiveNormalizationExecution.subA_run_with];try solve [finish_frame].
    pose proof (IHF m n t1 u du) as H1;pose proof (IHX m n t2 u du) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2).
    destruct (outcome (PositiveNormalizationExecution.subA_run_with stage ap df t1 u du)) as [[a|q]|];
    destruct (outcome (PositiveNormalizationExecution.subN_run_with stage ap dx t2 u du)) as [x|];
      try solve [finish_frame].
    destruct (subst_at_costed m n t1 u) as [f' cf];destruct (subst_at_costed m n t2 u) as [x' cx].
    pose proof (HA (m+n) q f' x' x) as H3;rewrite (refined_out _ _ _ H3);finish_frame.
  - intros da IHA dx IHX m n t u du;destruct t;
      cbn [subW_run_with PositiveNormalizationExecution.subW_run_with];try solve [finish_frame].
    destruct t1;cbn [subW_run_with PositiveNormalizationExecution.subW_run_with];try solve [finish_frame].
    pose proof (IHA m n t1_1 u du) as H1;pose proof (IHX m n t2 u du) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2);finish_frame.
  - intros w IH m n t u du;destruct t;
      cbn [subW_run_with PositiveNormalizationExecution.subW_run_with];try solve [finish_frame].
    pose proof (IH m n t1 u du) as H;rewrite (refined_out _ _ _ H);finish_frame.
Qed.
Theorem app_refined stage ap bp : SubRefines ap bp ->
  AppRefines (PositiveNormalizationExecution.app_run stage ap) (app_run stage bp).
Proof.
  intros HA n df;revert n;induction df as [a|da IHA db IHB|w q IH];intros n f u du.
  - cbn [app_run app_run_with PositiveNormalizationExecution.app_run PositiveNormalizationExecution.app_run_with];finish_frame.
  - destruct f;cbn [app_run app_run_with PositiveNormalizationExecution.app_run PositiveNormalizationExecution.app_run_with];
      try solve [finish_frame].
    pose proof (HA 0 n db f2 u du) as H;rewrite (refined_out _ _ _ H);finish_frame.
  - cbn [app_run app_run_with PositiveNormalizationExecution.app_run PositiveNormalizationExecution.app_run_with].
    destruct (witness_target_costed f w) as [g c];destruct g;try solve [finish_frame].
    pose proof (IH n t u du) as H;unfold app_run in H.
    rewrite (refined_out _ _ _ H);finish_frame.
Qed.
Corollary sub_run_refined stage ap bp : AppRefines ap bp ->
  SubRefines (PositiveNormalizationExecution.sub_run stage ap) (sub_run stage bp).
Proof. intros H m n d t u du;exact (proj1 (sub_refined stage ap bp H) d m n t u du). Qed.
Theorem workers_refined stage :
  AppRefines (fst (PositiveNormalizationExecution.workers_run stage)) (fst (workers_run stage)) /\
  SubRefines (snd (PositiveNormalizationExecution.workers_run stage)) (snd (workers_run stage)).
Proof.
  induction stage as [|stage [HA HS]];cbn [workers_run PositiveNormalizationExecution.workers_run fst snd].
  - assert (H:AppRefines PositiveNormalizationExecution.reject_run reject_run).
    { intros n d f u du;unfold reject_run,PositiveNormalizationExecution.reject_run;finish_frame. }
    split;[exact H|apply sub_run_refined,H].
  - assert (H:AppRefines (PositiveNormalizationExecution.app_run (S stage)
      (snd (PositiveNormalizationExecution.workers_run stage))) (app_run (S stage) (snd (workers_run stage)))).
    { apply app_refined,HS. }
    split;[exact H|apply sub_run_refined,H].
Qed.
Corollary apply_refined stage : AppRefines (PositiveNormalizationExecution.apply_run stage) (apply_run stage).
Proof. apply workers_refined. Qed.
Corollary substitute_refined stage : SubRefines (PositiveNormalizationExecution.substitute_run stage) (substitute_run stage).
Proof. apply workers_refined. Qed.
End SerializedNormalizationExecution.
Print Assumptions SerializedNormalizationExecution.sub_refined.
Print Assumptions SerializedNormalizationExecution.app_refined.
Print Assumptions SerializedNormalizationExecution.workers_refined.

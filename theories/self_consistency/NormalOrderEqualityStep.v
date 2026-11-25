(** An executable ORIGINAL StepCode for the annotated normal-order step.
    The scan charges both recursive branches, including unused branches;
    target construction uses the existing costed annotated substitution. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateProfileEquality CertificateEndpointCost.

Module NormalOrderEqualityStep.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateProfileEquality.CertificateProfileEquality CertificateEndpointCost.CertificateEndpointCost.

Fixpoint scan {n} (t : Term nat n) : option (StepCode n)*nat :=
  match t with
  | 𝓤 _|var _=>(None,1)
  | Π A B=>let a:=scan A in let b:=scan B in
      (match fst a with Some p=>Some(PiLeft p B)|None=>option_map(PiRight A)(fst b)end,
       1+snd a+snd b)
  | lam A B=>let a:=scan A in let b:=scan B in
      (match fst a with Some p=>Some(LamLeft p B)|None=>option_map(LamRight A)(fst b)end,
       1+snd a+snd b)
  | app f u=>let a:=scan f in let b:=scan u in
      (match f with lam A t=>Some(Contract A t u)|_=>
         match fst a with Some p=>Some(AppLeft p u)|None=>option_map(AppRight f)(fst b)end end,
       1+snd a+snd b)
  end.

Theorem scan_work n (t : Term nat n) : snd(scan t)=nodes t.
Proof. induction t;cbn [scan snd nodes];try reflexivity;lia. Qed.

Theorem scan_spec n (t : Term nat n) :
  match fst(scan t) with
  |Some p=>step_source p=t /\ RkEval.normal_step t=Some(step_target p)
  |None=>RkEval.normal_step t=None end.
Proof.
  induction t;try reflexivity.
  - cbn [scan fst];destruct(scan t1)as[[p|]c],(scan t2)as[[q|]d];
      cbn [fst] in IHt1,IHt2|-*;cbn [option_map step_source step_target RkEval.normal_step];
      try match type of IHt1 with _ /\ _=>destruct IHt1 as [EP ET]end;
      try match type of IHt2 with _ /\ _=>destruct IHt2 as [EQ EU]end;
      rewrite ?ET,?EU,?IHt1,?IHt2;try (split;[congruence|reflexivity]);reflexivity.
  - cbn [scan fst];destruct(scan t1)as[[p|]c],(scan t2)as[[q|]d];
      cbn [fst] in IHt1,IHt2|-*;cbn [option_map step_source step_target RkEval.normal_step];
      try match type of IHt1 with _ /\ _=>destruct IHt1 as [EP ET]end;
      try match type of IHt2 with _ /\ _=>destruct IHt2 as [EQ EU]end;
      rewrite ?ET,?EU,?IHt1,?IHt2;try (split;[congruence|reflexivity]);reflexivity.
  - destruct t1.
    4: { cbn [scan fst step_source step_target RkEval.normal_step];split;reflexivity. }
    all: match type of IHt1 with context[fst(scan ?f)]=>
      change (match (match fst(scan f) with
        |Some p=>Some(AppLeft p t2)|None=>option_map(AppRight f)(fst(scan t2))end) with
        |Some p=>step_source p=app f t2 /\
          RkEval.normal_step(app f t2)=Some(step_target p)
        |None=>RkEval.normal_step(app f t2)=None end);
      destruct(scan f)as[[p|]c],(scan t2)as[[q|]d];
      cbn [fst option_map] in IHt1,IHt2|-*;
      try match type of IHt1 with _ /\ _=>destruct IHt1 as [EP ET]end;
      try match type of IHt2 with _ /\ _=>destruct IHt2 as [EQ EU]end;
      cbn [step_source step_target];
      change (RkEval.normal_step(app f t2)) with
        (match RkEval.normal_step f with Some g=>Some(app g t2)
          |None=>option_map(app f)(RkEval.normal_step t2)end);
      try rewrite ET;try rewrite EU;try rewrite IHt1;try rewrite IHt2;
      cbn [option_map];intuition congruence
      end.
Qed.

Definition advance {n} (t : Term nat n) : option(StepCode n*Term nat n)*nat :=
  let s:=scan t in match fst s with
  |None=>(None,1+snd s)
  |Some p=>let r:=step_endpoints_run p in (Some(p,snd(fst r)),2+snd s+snd r)
  end.

Theorem advance_value n (t : Term nat n) p u : fst(advance t)=Some(p,u) ->
  step_source p=t /\ step_target p=u /\ RkEval.normal_step t=Some u.
Proof.
  pose proof(scan_spec _ t)as H;unfold advance;destruct(scan t)as[[q|]c];
    cbn [fst] in H|-*;[|discriminate].
  rewrite step_endpoints_value;cbn [snd];intro E;injection E as E1 E2;
    subst p u;tauto.
Qed.

Theorem advance_none n (t : Term nat n) : fst(advance t)=None <-> RkEval.normal_step t=None.
Proof.
  pose proof(scan_spec _ t)as H;unfold advance;destruct(scan t)as[[q|]c];
    cbn [fst] in H|-*;[destruct H as[_ H];rewrite H|rewrite H];split;intro;congruence.
Qed.

Definition charge M:=3+M+8*(M+1)^4*M.
Theorem advance_work n (t : Term nat n) M : nodes t<=M -> snd(advance t)<=charge M.
Proof.
  intro HM;pose proof(scan_work _ t)as HW;pose proof(scan_spec _ t)as HS.
  unfold advance;destruct(scan t)as[[p|]c];cbn [fst snd] in HW,HS|-*.
  - destruct HS as[ES ET];pose proof(step_mass_source _ p)as HP;rewrite ES in HP.
    pose proof(step_endpoints_work _ p M ltac:(lia));unfold charge;nia.
  - unfold charge;nia.
Qed.

End NormalOrderEqualityStep.
Print Assumptions NormalOrderEqualityStep.scan_spec.
Print Assumptions NormalOrderEqualityStep.advance_value.
Print Assumptions NormalOrderEqualityStep.advance_none.
Print Assumptions NormalOrderEqualityStep.advance_work.

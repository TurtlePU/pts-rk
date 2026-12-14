(** Full execution work of the actual pullback-list checker. Every program,
    equality comparison and original normal step is included. Serialized input
    decoding is a separate compositional cost. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes
  PositiveNormalizationReductionProfile PositiveNormalizationSyntaxBounds
  StandardReductionPrograms StandardWitnessBounds StandardPullbackTrace
  StandardProgramCosts StandardWitnessEnvelopes NormalOrderCosts StructuralEqualityCosts.
Import ListNotations.

Module StandardTraceCosts.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  StandardReductionPrograms.StandardReductionPrograms StandardWitnessBounds.StandardWitnessBounds
  StandardPullbackTrace.StandardPullbackTrace StandardProgramCosts.StandardProgramCosts
  StandardWitnessEnvelopes.StandardWitnessEnvelopes NormalOrderCosts.NormalOrderCosts
  StructuralEqualityCosts.StructuralEqualityCosts.

Fixpoint check_costed {n} (t u : Term nat n) ps : bool*nat := match ps with
  | []=>(false,1)
  | p::qs=>let '(o,c):=execute_costed p t in match o with
      None=>(false,c+3)
    | Some w=>let '(e,ce):=term_costed w u in match qs with
        []=>(e,c+ce+3)
      | _::_=>let '(a,ca):=normal_costed t in let '(b,cb):=normal_costed u in
        match a,b with
          Some s,Some v=>let '(e',d):=check_costed s v qs in (e&&e',c+ce+ca+cb+d+5)
        | _,_=>(false,c+ce+ca+cb+5) end end end end.

Theorem check_costed_correct ps : forall n (t u : Term nat n),
  fst (check_costed t u ps)=check_trace t u ps.
Proof.
  induction ps as [|p ps IH]; intros n t u; [reflexivity|].
  cbn [check_costed check_trace]; pose proof (execute_costed_correct p _ t) as E.
  destruct (execute_costed p t) as [[w|] c]; cbn [fst] in E; rewrite <-E; [|reflexivity].
  pose proof (term_costed_correct _ w _ u) as EE.
  destruct (term_costed w u) as [e ce]; cbn [fst] in EE; rewrite <-EE.
  destruct ps as [|q qs]; [cbn [fst]; now rewrite Bool.andb_true_r|].
  pose proof (normal_costed_correct _ t) as Et; pose proof (normal_costed_correct _ u) as Eu.
  destruct (normal_costed t) as [[s|] ca],(normal_costed u) as [[v|] cb];
    cbn [fst] in Et,Eu; rewrite <-Et; try rewrite <-Eu;
    cbn [fst]; try solve [destruct e; reflexivity].
  pose proof (IH _ s v) as Ep; destruct (check_costed s v (q::qs)); cbn [fst] in Ep|-*; now rewrite Ep.
Qed.

Definition EncodingPrefix {n} k (t : Term nat n) M :=
  forall j u,Steps j t u -> j<=k -> encodingSize u<=M.

Lemma encoding_prefix_root n k (t : Term nat n) M : EncodingPrefix k t M -> encodingSize t<=M.
Proof. intro H; exact (H 0 t (steps_zero t) ltac:(lia)). Qed.

Lemma encoding_prefix_tail n k (t u : Term nat n) M :
  RkEval.normal_step t=Some u -> EncodingPrefix (S k) t M -> EncodingPrefix k u M.
Proof.
  intros E H j v P Hj; apply (H (S j) v); [|lia].
  econstructor; [apply RkEval.normal_step_sound; exact E|exact P].
Qed.

Definition row_charge M K:=execution_cap M K+M+2*normal_charge M+5.

Theorem valid_trace_cost n (t u : Term nat n) ps : TraceValid t u ps ->
  forall M K,Forall (fun p=>steps p<=K) ps ->
  EncodingPrefix (length ps) t M -> EncodingPrefix (length ps) u M ->
  snd (check_costed t u ps)<=length ps*row_charge M K.
Proof.
  intro H; induction H as [t u p E|t u s v p ps E Et Eu H IH]; intros M K HF HT HU.
  - inversion HF as [|p' ps' Hp Hps]; subst.
    pose proof (encoding_prefix_root _ _ _ _ HT) as Ht.
    pose proof (encoding_prefix_root _ _ _ _ HU) as Hu.
    pose proof (execute_costed_uniform _ _ _ _ K M E Hp Ht) as HC.
    pose proof (execute_costed_correct p _ t) as EC.
    cbn [check_costed]; destruct (execute_costed p t) as [o c]; cbn [fst snd] in EC,HC.
    rewrite E in EC; subst o.
    pose proof (term_costed_bound _ u _ u) as HE; destruct (term_costed u u); cbn [snd] in HE|-*.
    cbn [length]; unfold row_charge,execution_cap in *; lia.
  - inversion HF as [|p' ps' Hp Hps]; subst.
    pose proof (encoding_prefix_root _ _ _ _ HT) as Ht.
    pose proof (encoding_prefix_root _ _ _ _ HU) as Hu.
    pose proof (IH M K Hps (encoding_prefix_tail _ _ _ _ _ Et HT)
      (encoding_prefix_tail _ _ _ _ _ Eu HU)) as HI.
    pose proof (execute_costed_uniform _ _ _ _ K M E Hp Ht) as HC.
    pose proof (execute_costed_correct p _ t) as EC.
    pose proof (normal_costed_correct _ t) as ENt; pose proof (normal_costed_correct _ u) as ENu.
    pose proof (Nat.le_trans _ _ _ (normal_costed_bound _ t) (normal_charge_mono _ _ Ht)) as Ct.
    pose proof (Nat.le_trans _ _ _ (normal_costed_bound _ u) (normal_charge_mono _ _ Hu)) as Cu.
    destruct ps as [|q qs]; [exfalso; exact (trace_nonempty _ _ _ _ H eq_refl)|].
    cbn [check_costed]; destruct (execute_costed p t) as [o c]; cbn [fst snd] in EC,HC.
    rewrite E in EC; subst o.
    pose proof (term_costed_bound _ u _ u) as HE; destruct (term_costed u u) as [b ce]; cbn [snd] in HE.
    destruct (normal_costed t) as [ot ct],(normal_costed u) as [ou cu]; cbn [fst snd] in ENt,ENu,Ct,Cu.
    rewrite Et in ENt; rewrite Eu in ENu; subst ot ou.
    change (snd (let '(e',d):=check_costed s v (q::qs) in
      (b&&e',c+ce+ct+cu+d+5))<=length (p::q::qs)*row_charge M K).
    destruct (check_costed s v (q::qs)); cbn [snd] in HI|-*.
    fold (execution_cap M K) in HC.
    cbn [length] in HI|-*; unfold row_charge in HI|-*; nia.
Qed.

Lemma initial_encoding_prefix n k (t : Term nat n) S : encodingSize t<=S ->
  EncodingPrefix k t (S^(3^k)).
Proof.
  intros HS j u P Hj; eapply Nat.le_trans; [exact (walk_encoding _ _ _ _ P)|].
  eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HS|].
  apply Nat.pow_le_mono_r; [pose proof (encoding_positive _ t); lia|apply Nat.pow_le_mono_r; lia].
Qed.

Corollary checked_trace_cost ps n (t u : Term nat n) S K :
  check_trace t u ps=true -> Forall (fun p=>steps p<=K) ps -> encodingSize t<=S -> encodingSize u<=S ->
  snd (check_costed t u ps)<=length ps*row_charge (S^(3^length ps)) K.
Proof.
  intros HC HF Ht Hu; apply valid_trace_cost; [apply checked_trace,HC|exact HF| |];
    apply initial_encoding_prefix; assumption.
Qed.

End StandardTraceCosts.
Print Assumptions StandardTraceCosts.check_costed_correct.
Print Assumptions StandardTraceCosts.encoding_prefix_root.
Print Assumptions StandardTraceCosts.encoding_prefix_tail.
Print Assumptions StandardTraceCosts.valid_trace_cost.
Print Assumptions StandardTraceCosts.initial_encoding_prefix.
Print Assumptions StandardTraceCosts.checked_trace_cost.

(** A finite list of executable standard witnesses records every pullback
    iteration. Its counters and serialized code have one elementary bound;
    the list is not an assertion that only the final witness is small. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  PositiveNormalizationReductionProfile StandardReduction StandardReductionPrograms
  StandardReductionPullback StandardTransportWitnesses.
Import ListNotations.

Module StandardPullbackTrace.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  StandardReduction.StandardReduction StandardReductionPrograms.StandardReductionPrograms
  StandardReductionPullback.StandardReductionPullback StandardTransportWitnesses.StandardTransportWitnesses.

Inductive NormalPath {n} : nat -> Term nat n -> Term nat n -> Prop :=
| normal_path_zero t : NormalPath 0 t t
| normal_path_step k t u v : RkEval.normal_step t=Some u -> NormalPath k u v -> NormalPath (S k) t v.

Lemma normal_path_walk n k (t u : Term nat n) : NormalPath k t u -> Steps k t u.
Proof. intro H; induction H; [constructor|econstructor; [apply RkEval.normal_step_sound; exact H|exact IHNormalPath]]. Qed.

Inductive TraceValid {n} : Term nat n -> Term nat n -> list Program -> Prop :=
| trace_last t u p : execute p t=Some u -> TraceValid t u [p]
| trace_next t u s v p ps : execute p t=Some u ->
    RkEval.normal_step t=Some s -> RkEval.normal_step u=Some v ->
    TraceValid s v ps -> TraceValid t u (p::ps).

Fixpoint check_trace {n} (t u : Term nat n) ps : bool := match ps with
  | []=>false
  | p::qs=>match execute p t with None=>false|Some w=>term_eqb w u &&
      match qs with []=>true|_::_=>match RkEval.normal_step t,RkEval.normal_step u with
        Some s,Some v=>check_trace s v qs|_,_=>false end end end end.

Lemma trace_nonempty n (t u : Term nat n) ps : TraceValid t u ps -> ps<>[].
Proof. intro H; destruct H; discriminate. Qed.

Theorem trace_checked n (t u : Term nat n) ps : TraceValid t u ps -> check_trace t u ps=true.
Proof.
  intro H; induction H; cbn [check_trace]; rewrite H;
    assert (EU : term_eqb u u=true) by (apply term_eqb_correct; reflexivity); rewrite EU.
  - reflexivity.
  - destruct ps; [exfalso; exact (trace_nonempty _ _ _ _ H2 eq_refl)|].
    now rewrite H0,H1.
Qed.

Theorem checked_trace ps : forall n (t u : Term nat n),check_trace t u ps=true -> TraceValid t u ps.
Proof.
  induction ps as [|p ps IH]; intros n t u E; [discriminate|].
  cbn [check_trace] in E; destruct (execute p t) as [w|] eqn:EW; try discriminate.
  apply andb_true_iff in E as [EE ER]; apply term_eqb_correct in EE; subst w.
  destruct ps as [|q qs]; [constructor; exact EW|].
  destruct (RkEval.normal_step t) as [s|] eqn:ES; try discriminate;
    destruct (RkEval.normal_step u) as [v|] eqn:EV; try discriminate.
  econstructor; [exact EW|exact ES|exact EV|apply IH,ER].
Qed.

Fixpoint encode_trace ps : code := match ps with
  | []=>Atom GEmpty|p::qs=>Pair (encode p) (encode_trace qs) end.

Theorem pullback_trace n k (u v : Term nat n) : NormalPath k u v ->
  forall M,PrefixBound k u M -> forall t (p : Std t u),
  exists s ps, NormalPath k t s /\ TraceValid t u ps /\ length ps=S k /\
    Forall (fun q=>steps q+1<=(M+2)^k*(count p+1)) ps /\
    code_size (encode_trace ps)<=S k*(2+5*M+2*(M+2)^k*(count p+1))+1.
Proof.
  intro H; induction H; intros M HM s p.
  - exists s,[program_of_standard p]; split; [constructor|].
    split; [constructor; apply standard_execution|]; split; [reflexivity|]; split.
    + constructor; [rewrite standard_steps; cbn [Nat.pow]; lia|constructor].
    + pose proof (HM 0 t (steps_zero t) ltac:(lia)) as HT.
      pose proof (standard_code_size _ _ _ p); cbn [encode_trace code_size Nat.pow]; lia.
  - destruct (pullback _ _ _ H _ p) as [s' [q [ES HQ]]].
    destruct (IHNormalPath M (prefix_tail _ _ _ _ _ (RkEval.normal_step_sound _ _ H) HM) s' q)
      as [z [ps [HP [HT [HL [HF HC]]]]]].
    pose proof (HM 0 t (steps_zero t) ltac:(lia)) as Ht.
    assert (HB : (M+2)^k*(count q+1)<=(M+2)^(S k)*(count p+1)).
    { rewrite Nat.pow_succ_r'; nia. }
    assert (HB0 : count p+1<=(M+2)^(S k)*(count p+1)).
    { pose proof (Nat.pow_nonzero (M+2) (S k) ltac:(lia)); nia. }
    exists z,(program_of_standard p::ps); split; [econstructor; eassumption|].
    split; [econstructor; [apply standard_execution|exact ES|exact H|exact HT]|].
    split; [cbn [length]; lia|]; split.
    + constructor; [now rewrite standard_steps|].
      eapply Forall_impl with (P:=fun x=>steps x+1<=(M+2)^k*(count q+1)).
      * intros x HX; exact (Nat.le_trans _ _ _ HX HB).
      * exact HF.
    + pose proof (standard_code_size _ _ _ p); cbn [encode_trace code_size]; nia.
Qed.

Corollary bounded_pullback_trace n k (u v : Term nat n) : NormalPath k u v -> forall t (p : Std t u),
  exists s ps, NormalPath k t s /\ check_trace t u ps=true /\ length ps=S k /\
    Forall (fun q=>steps q+1<=(nodes u^(2^k)+2)^k*(count p+1)) ps /\
    code_size (encode_trace ps)<=S k*(2+5*nodes u^(2^k)+2*(nodes u^(2^k)+2)^k*(count p+1))+1.
Proof.
  intros H t p; destruct (pullback_trace _ _ _ _ H _ (initial_bound _ _ _) _ p)
    as [s [ps [HP [HT [HL [HF HC]]]]]].
  exists s,ps; split; [exact HP|]; split; [apply trace_checked,HT|]; auto.
Qed.

End StandardPullbackTrace.
Print Assumptions StandardPullbackTrace.normal_path_walk.
Print Assumptions StandardPullbackTrace.trace_checked.
Print Assumptions StandardPullbackTrace.checked_trace.
Print Assumptions StandardPullbackTrace.pullback_trace.
Print Assumptions StandardPullbackTrace.bounded_pullback_trace.

(** Complete serialized comparison checking and a fixed tower-height work
    envelope. The target term is bounded from the first checked program; it
    need not be supplied with an independent size or typing assumption. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  PositiveNormalizationSyntaxBounds StandardReductionPrograms StandardWitnessBounds
  StandardHeadCosts StandardPullbackTrace StandardWitnessEnvelopes
  NormalOrderCosts StandardTraceCosts StandardTraceDecoding ElementaryTowerEnvelopes.
Import ListNotations.

Module StandardTraceChecking.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  StandardReductionPrograms.StandardReductionPrograms StandardWitnessBounds.StandardWitnessBounds
  StandardHeadCosts.StandardHeadCosts StandardPullbackTrace.StandardPullbackTrace
  StandardWitnessEnvelopes.StandardWitnessEnvelopes NormalOrderCosts.NormalOrderCosts
  StandardTraceCosts.StandardTraceCosts StandardTraceDecoding.StandardTraceDecoding
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition serialized_check {n} (t u : Term nat n) c:=match decode_trace c with
  | Some ps=>check_trace t u ps|None=>false end.
Definition serialized_run {n} (t u : Term nat n) c : bool*nat :=
  let '(o,d):=trace_run c in match o with
    None=>(false,d+1)
  | Some ps=>let '(b,k):=check_costed t u ps in (b,d+k+1) end.

Theorem serialized_correct n (t u : Term nat n) c : fst (serialized_run t u c)=serialized_check t u c.
Proof.
  unfold serialized_run,serialized_check; pose proof (trace_value c) as E.
  destruct (trace_run c) as [[ps|] d]; cbn [fst] in E; rewrite <-E; [|reflexivity].
  pose proof (check_costed_correct ps _ t u) as H; destruct (check_costed t u ps); exact H.
Qed.

Corollary encoded_correct ps n (t u : Term nat n) :
  fst (serialized_run t u (encode_trace ps))=check_trace t u ps.
Proof. rewrite serialized_correct; unfold serialized_check; now rewrite trace_roundtrip. Qed.

Theorem encoded_cost ps n (t u : Term nat n) :
  snd (serialized_run t u (encode_trace ps))<=24*code_size (encode_trace ps)+snd (check_costed t u ps)+1.
Proof.
  pose proof (trace_work (encode_trace ps)) as H.
  pose proof (trace_value (encode_trace ps)) as E; rewrite trace_roundtrip in E.
  unfold serialized_run; destruct (trace_run (encode_trace ps)) as [o d]; cbn [fst snd] in E,H; subst o.
  destruct (check_costed t u ps); cbn [snd]; lia.
Qed.

Lemma trace_length ps : length ps<=code_size (encode_trace ps).
Proof. induction ps; cbn [length encode_trace code_size]; lia. Qed.

Definition checking_cap S K N C:=24*C+N*row_charge (S^(3^N)) K+1.
Definition checking_expression :=
  let m:=growth 3 (Input 0) (Input 2) in
  let x:=growth 3 m (Input 1) in
  let e:=Product (Sum (Input 1) x) (Sum (head_expression x) (Constant 5)) in
  let normal:=Product m (Sum (head_expression m) (Constant 5)) in
  let row:=Sum (Sum e m) (Sum (Product (Constant 2) normal) (Constant 5)) in
  Sum (Sum (Product (Constant 24) (Input 3)) (Product (Input 2) row)) (Constant 1).
Definition parameters4 S K N C i:=match i with 0=>S|1=>K|2=>N|3=>C|_=>0 end.

Lemma checking_expression_value S K N C :
  value checking_expression (parameters4 S K N C)=checking_cap S K N C.
Proof.
  change (24*C+N*((execution_cap (S^(3^N)) K+S^(3^N))+
    (2*normal_charge (S^(3^N))+5))+1=checking_cap S K N C).
  unfold checking_cap,row_charge; now rewrite Nat.add_assoc.
Qed.

Theorem checking_cap_tower h seed S K N C : 24<=seed ->
  S<=tower h seed -> K<=tower h seed -> N<=tower h seed -> C<=tower h seed ->
  checking_cap S K N C<=tower (h+57) (seed+19).
Proof.
  intros Hseed HS HK HN HC.
  pose proof (expression_bound checking_expression h seed (parameters4 S K N C)) as H.
  specialize (H ltac:(intros [|[|[|[|i]]]]; cbn [parameters4]; lia)
    ltac:(change (24<=seed); exact Hseed)).
  rewrite checking_expression_value in H.
  change (checking_cap S K N C<=tower (h+57) (seed+19)) in H; exact H.
Qed.

Theorem serialized_tower ps n (t u : Term nat n) h seed S K :
  check_trace t u ps=true -> Forall (fun p=>steps p<=K) ps ->
  encodingSize t<=S -> encodingSize u<=S -> 24<=seed ->
  S<=tower h seed -> K<=tower h seed -> code_size (encode_trace ps)<=tower h seed ->
  snd (serialized_run t u (encode_trace ps))<=tower (h+57) (seed+19).
Proof.
  intros HC HF Ht Hu Hseed HS HK Hcode.
  pose proof (checked_trace_cost _ _ _ _ S K HC HF Ht Hu) as Hwork.
  pose proof (encoded_cost ps _ t u) as Hdecode.
  pose proof (trace_length ps) as Hlen.
  eapply Nat.le_trans with (m:=checking_cap S K (length ps) (code_size (encode_trace ps))).
  - unfold checking_cap; lia.
  - apply checking_cap_tower; try assumption; lia.
Qed.

Lemma target_encoding ps n (t u : Term nat n) S K : check_trace t u ps=true ->
  Forall (fun p=>steps p<=K) ps -> encodingSize t<=S -> encodingSize u<=S^(3^K).
Proof.
  destruct ps as [|p ps]; [discriminate|]; cbn [check_trace].
  destruct (execute p t) as [w|] eqn:E; [|discriminate].
  intros HC HF HS; apply andb_true_iff in HC as [HE _]; apply term_eqb_correct in HE; subst w.
  inversion HF as [|p' ps' Hp Hps]; subst.
  eapply Nat.le_trans; [exact (execution_encoding _ _ _ _ E)|].
  eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HS|].
  apply Nat.pow_le_mono_r; [pose proof (encoding_positive _ t); lia|apply Nat.pow_le_mono_r; lia].
Qed.

Theorem unary_serialized_tower ps n (t u : Term nat n) h seed :
  check_trace t u ps=true -> Forall (fun p=>steps p<=tower h seed) ps ->
  encodingSize t<=tower h seed -> 24<=seed -> code_size (encode_trace ps)<=tower h seed ->
  snd (serialized_run t u (encode_trace ps))<=tower (h+63) (seed+21).
Proof.
  intros HC HF Ht Hseed Hcode; set (T:=tower h seed) in *.
  pose proof (target_encoding _ _ _ _ T T HC HF Ht) as Hu.
  assert (Hg : T^(3^T)<=tower (h+6) (seed+2)).
  { pose proof (expression_bound (growth 3 (Input 0) (Input 1)) h seed (fun _=>T)
      ltac:(intro; reflexivity) ltac:(change (3<=seed); lia)) as H; exact H. }
  assert (HT : T<=tower (h+6) (seed+2)).
  { unfold T; eapply Nat.le_trans with (m:=tower h (seed+2));
      [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  pose proof (serialized_tower ps _ t u (h+6) (seed+2)
    (tower (h+6) (seed+2)) T HC HF ltac:(lia) ltac:(lia) ltac:(lia) (Nat.le_refl _) HT ltac:(lia)) as H.
  replace (h+6+57) with (h+63) in H by lia; replace (seed+2+19) with (seed+21) in H by lia; exact H.
Qed.

End StandardTraceChecking.
Print Assumptions StandardTraceChecking.serialized_correct.
Print Assumptions StandardTraceChecking.encoded_correct.
Print Assumptions StandardTraceChecking.encoded_cost.
Print Assumptions StandardTraceChecking.trace_length.
Print Assumptions StandardTraceChecking.checking_expression_value.
Print Assumptions StandardTraceChecking.checking_cap_tower.
Print Assumptions StandardTraceChecking.serialized_tower.
Print Assumptions StandardTraceChecking.target_encoding.
Print Assumptions StandardTraceChecking.unary_serialized_tower.

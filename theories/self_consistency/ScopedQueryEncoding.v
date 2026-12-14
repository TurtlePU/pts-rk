(** Compact serialization of successful existing traversals. Only weak-head
    query metadata is trimmed; source positive certificates stay unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization ReadbackScriptBounds
  PositiveNormalizationReductionProfile CertificateEndpointCost CertificateAdequacy ScopedTermZipper
  WeakHeadStepExecution ScopedQueryMoves ScopedQueryExecution WorkerReachability.
Module ScopedQueryEncoding.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization ReadbackScriptBounds.ReadbackScriptBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  CertificateEndpointCost.CertificateEndpointCost CertificateAdequacy ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution WorkerReachability.WorkerReachability.

Definition compact a:=match a with Down side=>Down side|Expand w=>Expand (trim_step w) end.
Definition encode_action a:=match a with
  |Down false=>Atom ERefl|Down true=>Atom EReduce|Expand w=>Pair (Atom ETrans) (encodeW w) end.
Fixpoint encode_actions xs:=match xs with Datatypes.nil=>Atom NZero
  |Datatypes.cons x xs=>Pair (encode_action x) (encode_actions xs) end.

Lemma trimmed_step w : forall n (t : Term nat n),
  WeakHeadStepExecution.run t (trim_step w)=WeakHeadStepExecution.run t w.
Proof.
  induction w as [da du|w IH];intros n t;destruct t;
    cbn [trim_step WeakHeadStepExecution.run];try reflexivity;now rewrite IH.
Qed.
Lemma trimmed_expand k w (x : configuration k) : expand (trim_step w) x=expand w x.
Proof. destruct x;unfold expand;rewrite trimmed_step;reflexivity. Qed.
Theorem compact_execution actions : forall k (x : configuration k),
  execute (map compact actions) x=execute actions x.
Proof.
  induction actions as [|a actions IH];intros k x;cbn [map execute];[reflexivity|].
  destruct a as [side|w];cbn [compact execute].
  - destruct (descend side x);[rewrite IH;reflexivity|reflexivity].
  - rewrite trimmed_expand;destruct (fst (expand w x)) as [[p y]|];[rewrite IH|];reflexivity.
Qed.

Lemma expanded_code k w (x y : configuration k) p M :
  nodes (root x)<=M -> fst (expand w x)=Some (p,y) ->
  code_size (encodeW (trim_step w))<=3*M.
Proof.
  destruct x as [n z t];intros HM EX;cbn [expand] in EX.
  destruct (WeakHeadStepExecution.run t w) as [[q|] c] eqn:E;cbn [fst] in EX;[|discriminate].
  assert (EW : witness_target t w=Some (step_target q)).
  { rewrite <-(WeakHeadStepExecution.run_target w _ t),E;reflexivity. }
  pose proof (witness_trim_size _ _ _ _ EW);pose proof (address_nodes _ _ z t);cbn [root] in HM;lia.
Qed.

Theorem execution_code actions : forall k (x y : configuration k) ps H M,
  Profile (root x) H M -> fst (execute actions x)=Some (y,ps) ->
  code_size (encode_actions (map compact actions))<=1+length actions*(3*M+3).
Proof.
  induction actions as [|a actions IH];intros k x y ps H M HP EX;
    cbn [execute fst] in EX;cbn [map encode_actions length code_size];[cbn;lia|].
  destruct a as [side|w].
  - destruct (descend side x) as [z|] eqn:E;cbn [fst] in EX;[|discriminate].
    assert (HZ : Profile (root z) H M) by (rewrite (descend_root side _ _ _ E);exact HP).
    pose proof (IH _ _ _ _ _ _ HZ EX);destruct side;cbn [compact encode_action code_size];nia.
  - destruct (expand w x) as [[[p z]|] c] eqn:E;cbn [fst] in EX;[|discriminate].
    destruct (fst (execute actions z)) as [[v qs]|] eqn:F;cbn [option_map] in EX;[|discriminate].
    injection EX as <- <-.
    destruct (expand_endpoints _ w x z p ltac:(rewrite E;reflexivity)) as [ES ET].
    assert (HZ : Profile (root z) H M).
    { eapply profile_after;[exact HP|rewrite <-ES,<-ET;apply CertificateAdequacy.step_code_sound]. }
    pose proof (IH _ _ _ _ _ _ HZ F) as HT.
    pose proof (expanded_code _ w x z p M (profile_nodes _ _ _ _ HP) ltac:(rewrite E;reflexivity)) as HW.
    cbn [compact encode_action code_size];nia.
Qed.

Theorem located_code k (base : Ctx nat k) source n (G : Ctx nat n) t H M :
  Profile source H M -> located base source G t ->
  exists actions (z : zipper n k) ps,
    fst (execute actions (Focus Top source))=Some (Focus z t,ps) /\ scope z base=G /\
    code_size (encode_actions actions)<=1+(H+M)*(3*M+3).
Proof.
  intros HP [z [[actions [ps EX]] EG]].
  pose proof (execution_code actions k (Focus Top source) (Focus z t) ps H M HP EX) as HC.
  pose proof (executed_action_bound actions k (Focus Top source) (Focus z t) ps H M HP EX) as HL.
  exists (map compact actions),z,ps;rewrite compact_execution;split;[exact EX|split;[exact EG|nia]].
Qed.
End ScopedQueryEncoding.
Print Assumptions ScopedQueryEncoding.compact_execution.
Print Assumptions ScopedQueryEncoding.execution_code.
Print Assumptions ScopedQueryEncoding.located_code.

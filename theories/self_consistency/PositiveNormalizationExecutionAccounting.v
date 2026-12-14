(** Exact accounting for the declared main-call trees. These lemmas bound
    stored data and charged primitives; they do not charge serialization or
    construct/bound native auxiliary proof witnesses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationExecutionTrace PositiveNormalizationSyntaxBounds.
Import ListNotations.

Module PositiveNormalizationExecutionAccounting.
Import PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.

Definition output_size {A}(enc:A->code)(o:option A) :=
  match o with None=>1 |Some x=>2+code_size(enc x)end.
Definition run_resource {A}(enc:A->code)(r:run A) :=
  main_calls r+primitive_charge r+field_volume r+output_size enc(outcome r).
Definition fields_volume fs := fold_right(fun c z=>code_size c+z)0 fs.
Definition children_resource cs :=
  fold_right(fun hc z=>history_calls(fst hc)+snd hc+history_volume(fst hc)+z)0 cs.

Lemma fields_volume_app fs gs :
  fields_volume(fs++gs)=fields_volume fs+fields_volume gs.
Proof. unfold fields_volume;induction fs;cbn[fold_right app]in *;lia. Qed.

Theorem wrap_resource A(enc:A->code) k fs out local cs :
  run_resource enc(wrap k fs out local cs)=
  1+local+fields_volume fs+output_size enc out+children_resource cs.
Proof.
 unfold run_resource,main_calls,field_volume,wrap.
 cbn[primitive_charge execution outcome history_calls history_volume].
 unfold fields_volume,children_resource.
 induction cs as[|[h c]cs IH];cbn[map fst snd fold_right]in *;lia.
Qed.

Lemma child_resource_bound A(enc:A->code)(r:run A) :
  history_calls(fst(child r))+snd(child r)+history_volume(fst(child r))
  <=run_resource enc r.
Proof. unfold child,run_resource,main_calls,field_volume;cbn;lia. Qed.
Lemma output_resource_bound A(enc:A->code)(r:run A) :
  output_size enc(outcome r)<=run_resource enc r.
Proof. unfold run_resource;lia. Qed.
Lemma calls_resource_bound A(enc:A->code)(r:run A) :
  main_calls r<=run_resource enc r.
Proof. unfold run_resource;lia. Qed.
Lemma volume_resource_bound A(enc:A->code)(r:run A) :
  field_volume r<=run_resource enc r.
Proof. unfold run_resource;lia. Qed.
Lemma charge_resource_bound A(enc:A->code)(r:run A) :
  primitive_charge r<=run_resource enc r.
Proof. unfold run_resource;lia. Qed.

Corollary encoded_resource_bound A(enc:A->code)(r:run A) :
  code_size(encode_history(execution r))<6*run_resource enc r.
Proof.
 pose proof(run_history_code_bound A r);unfold run_resource;lia.
Qed.

Lemma output_encoding_size A(enc:A->code)(out:option A) :
  code_size(match out with None=>Atom GEmpty
    |Some x=>Pair(Atom GExtend)(enc x)end)=output_size enc out.
Proof. destruct out;reflexivity. Qed.

Theorem frame_resource_bound A(enc:A->code) k stage cutoff scope t d u du
  out local cs extra s L :
  stage<=s ->cutoff<=s ->scope<=s ->
  code_size t<=3*s ->code_size u<=3*s ->
  code_size d<=s ->code_size du<=s ->
  s<=L ->1<=L ->local<=L ->output_size enc out<=L ->
  fields_volume extra<=L ->children_resource cs<=3*L ->
  run_resource enc(wrap k
    ([encode_nat stage;encode_nat cutoff;encode_nat scope;t;d;u;du;
      match out with None=>Atom GEmpty |Some x=>Pair(Atom GExtend)(enc x)end]++extra)
    out local cs)<=primitive_envelope L.
Proof.
 intros HS HM HN HT HU HD HDU HSL HL HC HO HE HCS.
 rewrite wrap_resource,fields_volume_app.
 cbn[fields_volume fold_right].
 rewrite output_encoding_size.
 pose proof(nat_code_value_bound stage).
 pose proof(nat_code_value_bound cutoff).
 pose proof(nat_code_value_bound scope).
 eapply Nat.le_trans with(m:=21*L+4);[lia|].
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.

End PositiveNormalizationExecutionAccounting.
Print Assumptions PositiveNormalizationExecutionAccounting.wrap_resource.
Print Assumptions PositiveNormalizationExecutionAccounting.frame_resource_bound.
Print Assumptions PositiveNormalizationExecutionAccounting.encoded_resource_bound.

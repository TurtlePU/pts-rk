From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals Streaming Projection BlockNames
  BorrowedCursor CompactViews PRAMScan PRAMNames PRAMProgram PRAMTables PRAMViews
  PRAMInline PRAMInlineProgram.
Import ListNotations.

(** A singleton hole at local depth k emits exactly the k-fold
    weakening of the argument. Its one-element metadata is constant
    size even for a large declared type. *)
Definition inputs_for q : list cell*list cell :=
  match q with
  | plain t => (annotate 0 t,[(index_token 0,0)])
  | displaced k t => (annotate 0 t,[(index_token k,k)])
  | beta b v => (annotate 0 v,annotate 0 b)
  end.

Lemma weakening_expansion t k :
  flat_map (expansion (annotate 0 t)) [(index_token k,k)]=Intervals.prefix (lift k 0 t).
Proof. cbn [flat_map]; unfold Streaming.expansion,Streaming.instruction; rewrite Nat.compare_refl,app_nil_r; apply lifted_prefix. Qed.

Lemma inputs_for_correct q : let '(arg,body):=inputs_for q in
  0<length arg /\ flat_map (expansion arg) body=Intervals.prefix (meaning q).
Proof.
  destruct q as [t|k t|b v]; cbn [inputs_for meaning]; split;
    try solve [destruct t; simpl; lia|destruct v; simpl; lia].
  - rewrite weakening_expansion, lift_zero; reflexivity.
  - apply weakening_expansion.
  - apply substitution_stream.
Qed.

Definition view_stages v T :=
  match v with None=>[scalar 0] |Some q=>
    let '(arg,body):=inputs_for q in full_inline arg body (Intervals.prefix T) end.

Theorem inline_demand_pram v T :
  let tr:=view_stages v T in let t:=size T in
  Forall legal_stage tr /\ work tr<=360*(t+1)*(scan_depth t+1) /\
  span tr<=360*(scan_depth t+1) /\ exists s, In s tr /\ output s 0=Nat.b2n (demand_value v T).
Proof.
  intros tr t; destruct v as [q|].
  - unfold tr,view_stages.
    pose proof (inputs_for_correct q) as H; destruct (inputs_for q) as [arg body]; destruct H as [P E].
    destruct (inline_machine arg body (Intervals.prefix T)) as [L [W [D [s [I O]]]]].
    rewrite prefix_length in W,D; repeat apply conj; try assumption; exists s; split; auto.
    rewrite O; apply f_equal, Bool.eq_true_iff_eq.
    cbn [demand_value]; rewrite generated_eq_spec,compare_view_exact,E by assumption.
    split; [apply prefix_inj|intros ->; reflexivity].
  - unfold tr,view_stages; split; [constructor; [apply scalar_legal|constructor]|].
    pose proof (stage_work_bound (scalar 0)) as Q; pose proof (stage_span_bound (scalar 0)) as R.
    change (stage_work (scalar 0)<=1*3) in Q; change (stage_span (scalar 0)<=3) in R.
    split; [change (stage_work (scalar 0)+0<=360*(t+1)*(scan_depth t+1)); nia|].
    split; [change (stage_span (scalar 0)+0<=360*(scan_depth t+1)); lia|].
    exists (scalar 0); split; [simpl; auto|reflexivity].
Qed.

Lemma closed_more t : forall j k, j<=k -> closed j t -> closed k t.
Proof.
  induction t; cbn [closed]; intros j k' L C; try tauto; try lia.
  destruct C; split; [eapply IHt1; eassumption|eapply IHt2; [|eassumption]]; destruct o; simpl; lia.
Qed.

Theorem weakening_at_closed_target k s T : closed 0 T ->
  (lift k 0 s=T <-> s=T).
Proof.
  intro C; split.
  - intros E; assert (N:closed 0 s).
    { apply (proj1 (closed_lift s k 0)); rewrite E; eapply closed_more; [|exact C]; lia. }
    now rewrite lift_closed in E by assumption.
  - intros ->; now rewrite lift_closed.
Qed.

Lemma view_lookup w text from to_ s t k :
  PRAMNames.fits w text -> closed 0 t ->
  from+size s<=length text -> to_+size t<=length text ->
  slice text from (size s)=Intervals.prefix s -> slice text to_ (size t)=Intervals.prefix t ->
  (((size s=?size t) && same_range w text from to_ (size s)) =
    compare_view (displaced k s) t).
Proof.
  intros F C I J S T; apply Bool.eq_true_iff_eq; rewrite andb_true_iff,Nat.eqb_eq,compare_view_exact.
  cbn [meaning]; rewrite weakening_at_closed_target by assumption.
  destruct (Nat.eq_dec (size s) (size t)) as [E|N].
  - rewrite same_range_spec by (assumption||lia); rewrite S,E,T.
    split; [intros [_ X]; now apply prefix_inj|intros ->; auto].
  - split; [intros [? _]; contradiction|intros ->; contradiction].
Qed.

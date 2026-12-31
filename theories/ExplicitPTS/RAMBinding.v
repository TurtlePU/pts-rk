From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMRows RAMAncestors.
Import ListNotations.

(** Query (i,k) asks for the declaration above the (k+1)-st binding edge
    on the path from i. Binary lifting skips the longest prefix with
    at most k binding edges. A zero-weight edge never names a binder. *)
Definition skip_block P W node remaining r :=
  if total P W r node <=? remaining then (jump P r node,remaining-total P W r node) else (node,remaining).
Fixpoint select_edge P W r node remaining := match r with
  | 0=>node | S b=>let '(u,k):=skip_block P W node remaining b in select_edge P W b u k end.
Definition meets P W i k d := cost P W d i=k /\ 0<W (steps P d i).
Lemma cost_monotone P W i a b : a<=b -> cost P W a i<=cost P W b i.
Proof. intro H;replace b with (a+(b-a)) by lia;rewrite cost_add;lia. Qed.
Lemma crossed P W i k d q : meets P W i k d -> (cost P W q i<=k <-> q<=d).
Proof.
  intros [E H];split.
  - intros Q;destruct (Nat.le_gt_cases q d);auto.
    assert (L:=cost_monotone P W i (d+1) q ltac:(lia));rewrite cost_add in L;cbn [cost] in L;lia.
  - intros B;rewrite <- E;now apply cost_monotone.
Qed.
Theorem select_exact P W r : forall i k d, d<2^r -> meets P W i k d ->
  select_edge P W r i k=steps P d i.
Proof.
  induction r; intros i k d D M;[cbn in D;replace d with 0 by lia;reflexivity|].
  cbn [select_edge]; unfold skip_block;rewrite totals,jumping;rewrite Nat.pow_succ_r' in D.
  destruct (Nat.leb_spec0 (cost P W (2^r) i) k).
  - assert (B : 2^r<=d) by (apply (crossed _ _ _ _ _ _ M);assumption).
    replace d with (2^r+(d-2^r)) in M |- * by lia.
    unfold meets in M;rewrite cost_add,steps_add in M;rewrite steps_add;apply IHr;[lia|unfold meets;lia].
  - assert (~2^r<=d) by (intros B;apply n;apply (crossed _ _ _ _ _ _ M);exact B).
    apply IHr;[lia|exact M].
Qed.
Lemma finds_edge P W i b : forall k, k<cost P W b i ->
  (forall j, W j<=1) -> exists d, d<b /\ meets P W i k d.
Proof.
  revert i;induction b;intros i k K U;cbn [cost] in K;[lia|].
  destruct (Nat.le_gt_cases (W i) k) as [L|L].
  - destruct (IHb (P i) (k-W i) ltac:(lia) U) as [d [D [E H]]].
    exists (S d);split;[lia|];unfold meets;cbn [cost steps];split;[lia|exact H].
  - exists 0;unfold meets;cbn [steps cost]; specialize (U i);intuition lia.
Qed.

Definition next_bank P W r (N K:bank) i := fst (skip_block P W (N i) (K i) r).
Definition left_bank P W r (N K:bank) i := snd (skip_block P W (N i) (K i) r).
Definition query_code n (next:bool) :=
  let u:=ReadAt LeftBank Lane in let k:=ReadAt LeftBank (plusE (Const n) Lane) in
  let w:=ReadAt RightBank (plusE (Const n) u) in
  Publish Lane (Select (ltE k w) (if next then u else k)
    (if next then ReadAt RightBank u else minusE k w)).
Definition query_stage P W n r (N K:bank) (next:bool) := Stage n
  (banks (packed n N K) (packed n (jump P r) (total P W r))) (query_code n next)
  (if next then next_bank P W r N K else left_bank P W r N K).
Lemma query_legal P W n r N K next : (forall i, i<n -> N i<n) -> legal_stage (query_stage P W n r N K next).
Proof.
  intros B;split;intros;[split;[assumption|]|assumption].
  change (i<n) in H;destruct next;cbn [query_stage output write_at local inputs query_code execute eval minusE ltE plusE calculate banks fst snd];
    repeat (rewrite packed_right || (rewrite packed_left by auto));
    unfold next_bank,left_bank,skip_block; destruct (Nat.ltb_spec0 (K i) (total P W r (N i))),
    (Nat.leb_spec0 (total P W r (N i)) (K i));try lia;reflexivity.
Qed.
Lemma jump_bound P n : (forall i,i<n->P i<n) -> forall r i, i<n->jump P r i<n.
Proof. induction r;intros;cbn [jump];auto. Qed.
Lemma next_bound P W n r N K : (forall i,i<n->P i<n)->(forall i,i<n->N i<n)->
  forall i,i<n->next_bank P W r N K i<n.
Proof. intros B C i I;unfold next_bank,skip_block;destruct (_ <=? _);cbn;auto using jump_bound. Qed.
Fixpoint query_stages P W n r N K := match r with 0=>[]
  | S b=>query_stage P W n b N K true :: query_stage P W n b N K false ::
    query_stages P W n b (next_bank P W b N K) (left_bank P W b N K) end.
Fixpoint query_answer P W r N K := match r with 0=>N | S b=>
    query_answer P W b (next_bank P W b N K) (left_bank P W b N K) end.
Lemma query_realizes P W r : forall N K i, query_answer P W r N K i=select_edge P W r (N i) (K i).
Proof. induction r;intros;cbn [query_answer select_edge];auto;rewrite IHr;unfold next_bank,left_bank;destruct (skip_block _ _ _ _ _);reflexivity. Qed.
Theorem binding_cost P W n r : (forall i,i<n->P i<n)->forall N K,(forall i,i<n->N i<n)->
  Forall legal_stage (query_stages P W n r N K) /\ work (query_stages P W n r N K)<=60*n*r /\
  span (query_stages P W n r N K)<=60*r.
Proof.
  intro B;induction r;intros N K C;[cbn;split;[constructor|lia]|].
  specialize (IHr _ (left_bank P W r N K) (next_bound P W n r N K B C)) as [L [M S0]].
  set (u:=query_stage P W n r N K true);set (v:=query_stage P W n r N K false).
  pose proof (stage_work_bound u);pose proof (stage_work_bound v);pose proof (stage_span_bound u);pose proof (stage_span_bound v).
  cbn [u v query_stage lanes local query_code budget expression_bound plusE ltE minusE Nat.max Nat.add] in H,H0,H1,H2.
  cbn [query_stages];fold u v;set (ss:=query_stages _ _ _ r _ _) in *.
  split;[constructor;[apply query_legal;exact C|constructor;[apply query_legal;exact C|exact L]]|].
  change (stage_work u+(stage_work v+work ss)<=60*n*S r /\ stage_span u+(stage_span v+span ss)<=60*S r);nia.
Qed.

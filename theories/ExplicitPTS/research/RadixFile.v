From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope
  CompactRecords ParallelJudgments TheoremFile CompactRefinement Framing RecordCodec.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker RadixCatalog RadixOperands.
Import ListNotations.
Set Implicit Arguments.

(** This directory describes the association of each operand with its
    position in the shared catalog. Prepared entries themselves contain
    only a length and a root name plus the group directory. *)
Fixpoint address (t:tree) (pool:list tree) : option nat :=
  match pool with
  | []=>None
  | u::rest=>if tree_eq t u then Some 0 else option_map S (address t rest)
  end.

Lemma address_member t pool : In t pool -> exists i, address t pool=Some i /\ nth_error pool i=Some t.
Proof.
  induction pool as [|u pool IH];[contradiction|]. cbn;intro M;destruct (tree_eq t u) as [->|N].
  - exists 0;auto.
  - assert (M':In t pool) by (destruct M as [Q|Q];[congruence|exact Q]).
    destruct (IH M') as [j [E J]]. rewrite E;exists (S j);auto.
Qed.

Definition indexed_bit pool cache (r:request) :=
  match r with
  | wants_type (descriptor _ (Some (beta b v))) (statement_field _) T =>
    if closed_dec 0 T then
      match address (mark 0 b) pool, address (embed T) pool with
      | Some i,Some j => catalog_application cache i j b T v
      | _,_ => false
      end
    else false
  | _ => bit_of r
  end.

Definition covered pool (r:request) :=
  match r with
  | wants_type (descriptor _ (Some (beta b v))) (statement_field _) T =>
      In (mark 0 b) pool /\ In (embed T) pool /\ ClosedTarget.closed 0 T
  | _ => True
  end.

Lemma bit_agrees pool r : covered pool r -> indexed_bit pool (prepare pool) r = bit_of r.
Proof.
  destruct r as [u|src dest T|l r|x];try reflexivity.
  destruct src as [o br|rk];try reflexivity.
  destruct br as [[p|k p|b v]|];try reflexivity.
  destruct dest;try reflexivity.
  cbn [covered indexed_bit];intros [B [D Closed]];destruct (closed_dec 0 T);[|contradiction].
  destruct (address_member _ _ B) as [i [I A]],(address_member _ _ D) as [j [J G]].
  rewrite I,J. apply Bool.eq_true_iff_eq.
  rewrite (@catalog_application_exact pool i j b T v A G Closed).
  cbn [bit_of ParallelJudgments.materialize demand_value];rewrite compare_view_exact;reflexivity.
Qed.

Definition evaluate (make_catalog:list tree->prepared) f :=
  if scoped_file f then
    let pool:=file_operands f in let cache:=make_catalog pool in
    forallb (indexed_bit pool cache) (requests f)
  else false.
Definition check_file := evaluate prepare.

Lemma check_file_agrees f : check_file f = CompactScope.check f.
Proof.
  unfold check_file,evaluate,CompactScope.check;rewrite scope_pass_exact;cbn [snd].
  destruct (scoped_file f) eqn:Scope;cbn [andb];[|reflexivity].
  rewrite (proj2 (proj2 (file_independence f))).
  apply Bool.eq_true_iff_eq;rewrite !forallb_forall.
  assert (Good:forall r,In r (requests f)->covered (file_operands f) r).
  { intros r H;destruct r as [u|src dest T|l r|x];cbn [covered];auto.
    destruct src as [o br|rk];cbn [covered];auto.
    destruct br as [[p|k p|b v]|];cbn [covered];auto.
    destruct dest;cbn [covered];auto.
    destruct (request_operands f o b v _ T H) as [B D];repeat split;try assumption.
    eapply request_domain_closed; eassumption. }
  split;intros All r R;specialize (All _ R);now rewrite bit_agrees in * by auto.
Qed.

Definition from_words (check:CompactMachine.library->bool) ws :=
  let xs:=records ws in
  aligned ws && if framed Framing.library xs then
    match CompactRecords.parse xs with Some f=>check f | None=>false end
    else false.
Definition check_words := from_words check_file.

Theorem compact_words_exact ws : check_words ws=true <->
  aligned ws=true /\ exists g (F:TheoremFile.file g),
    CompactRecords.represents (records ws) (encode_file F) /\ checked_file F.
Proof.
  unfold check_words,from_words;rewrite andb_true_iff,<-raw_check_exact.
  apply and_iff_compat_l. unfold raw_check.
  destruct (framed Framing.library (records ws)), (CompactRecords.parse (records ws));try reflexivity;now rewrite check_file_agrees.
Qed.
Print Assumptions check_file_agrees.
Print Assumptions compact_words_exact.

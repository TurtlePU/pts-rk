From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Checked File.
Import ListNotations.
Local Open Scope bool_scope.

(** output_to_source[i] gives the source call which produced binary call i.
    The verifier checks every edge in both directions at that call and checks
    the selected root. Unreachable source calls may have no image. *)
Fixpoint addresses (order ids : list nat) : option (list nat) :=
  match ids with
  | [] => Some []
  | i::rest => match nth_error order i, addresses order rest with
    | Some j,Some js => Some (j::js) | _,_ => None end end.

Definition original_call order c :=
  option_map (Ground.Call (Ground.rule_id c) (Ground.actuals c)) (addresses order (Ground.refs c)).

Fixpoint same_rows source order remaining output :=
  match remaining,output with
  | [],[] => true
  | i::more,c::cs =>
    match nth_error source i, original_call order c with
    | Some old,Some mapped => if Checked.call_eq mapped old then same_rows source order more cs else false
    | _,_ => false end
  | _,_ => false end.

Fixpoint unique (xs : list nat) :=
  match xs with [] => true | x::rest => negb (existsb (Nat.eqb x) rest) && unique rest end.

Lemma unique_sound xs : unique xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; cbn [unique]; intro H; constructor.
  - apply Bool.andb_true_iff in H as [H _]. apply Bool.negb_true_iff in H.
    intro member. assert (existsb (Nat.eqb x) xs = true) by
      (apply existsb_exists; exists x; split; [assumption|apply Nat.eqb_refl]).
    congruence.
  - apply IH. now apply Bool.andb_true_iff in H as [_ H].
Qed.

Definition agrees p q order :=
  if unique order then
    match nth_error order (Ground.root q) with
    | Some i => Nat.eqb i (Ground.root p) && same_rows (Ground.calls p) order order (Ground.calls q)
    | None => false end else false.

Lemma every_row source order ids cs : same_rows source order ids cs = true ->
  forall i c, nth_error cs i = Some c ->
    exists j, nth_error ids i = Some j /\
      exists old, nth_error source j = Some old /\ original_call order c = Some old.
Proof.
  revert ids; induction cs as [|c cs IH]; intros [|j rest] H [|i] x Ex;
    try discriminate; cbn in Ex; try discriminate;
    cbn [same_rows] in H;
    destruct (nth_error source j) as [old|] eqn:E; try discriminate;
    destruct (original_call order c) as [mapped|] eqn:M; try discriminate;
    destruct (Checked.call_eq mapped old) as [->|]; try discriminate.
  - inversion Ex; subst. exists j; split; [reflexivity|]. exists old; auto.
  - exact (IH rest H i x Ex).
Qed.

Theorem agrees_exact p q order : agrees p q order = true ->
  NoDup order /\ nth_error order (Ground.root q) = Some (Ground.root p) /\
  forall i c, nth_error (Ground.calls q) i = Some c ->
    exists j, nth_error order i = Some j /\ exists old,
    nth_error (Ground.calls p) j = Some old /\ original_call order c = Some old.
Proof.
  unfold agrees; destruct (unique order) eqn:H; [apply unique_sound in H|discriminate].
  destruct (nth_error _ _) as [i|]; [|discriminate].
  intros [E Hs]%Bool.andb_true_iff; apply Nat.eqb_eq in E; subst.
  repeat split; auto. eapply every_row; eauto.
Qed.

Definition seal p order ops :=
  match Ground.read None p with
  | Some (m,a) => match File.write m a ops with
    | Some file => match Checked.inspect file with Some q =>
       if agrees p q order then
         match Checked.read None file with Some _ => Some file | None => None end
       else None
      | None => None end | None => None end | None => None end.

Theorem selected p order ops file : seal p order ops = Some file ->
  exists m a q, Ground.read None p = Some (m,a) /\
    Checked.inspect file = Some q /\ agrees p q order = true /\
    File.read file = Some ((m,a),ops) /\ Checked.read None file = Some (m,a).
Proof.
  unfold seal. destruct (Ground.read None p) as [[m a]|] eqn:H; [|discriminate].
  destruct (File.write _ _ _) as [out|] eqn:W; [|discriminate].
  destruct (Checked.inspect _) as [q|] eqn:Q; [|discriminate].
  destruct (agrees _ _ _) eqn:A; [|discriminate].
  destruct (Checked.read _ _) as [[x y]|] eqn:R; [|discriminate].
  intros [= <-]. pose proof (File.read_written _ _ _ _ W) as F.
  destruct (Checked.sound _ _ _ _ R) as [os [t [E _]]].
  rewrite F in E; inversion E; subst; exists x,y,q; auto.
Qed.

Print Assumptions agrees_exact.
Print Assumptions selected.

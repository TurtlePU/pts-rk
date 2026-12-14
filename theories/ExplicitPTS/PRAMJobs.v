From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMProgram.
Import ListNotations.

(** Independent jobs have disjoint write banks. At a global clock tick,
    a job executes the instruction at that tick of its current stage.
    When its local barrier expires the next stage begins immediately.
    Read-only input banks may be shared across all jobs. *)
Record window := Window { starts_at:nat; action:stage }.
Definition ends_at w:= starts_at w+stage_span (action w).
Fixpoint timetable origin ss :=
  match ss with []=>[] | s::rest=>Window origin s :: timetable (origin+stage_span s) rest end.
Definition active w tick := starts_at w<=tick<ends_at w.

Lemma timetable_range ss : forall origin w, In w (timetable origin ss) ->
  origin<=starts_at w /\ ends_at w<=origin+span ss.
Proof.
  induction ss as [|s ss IH]; intros origin w I; [contradiction|].
  cbn [timetable] in I; rewrite span_cons; destruct I as [<-|I].
  - unfold ends_at; cbn [starts_at action]; lia.
  - specialize (IH _ _ I); lia.
Qed.

Lemma distinct_stages ss origin tick w z :
  In w (timetable origin ss) -> In z (timetable origin ss) ->
  active w tick -> active z tick -> w=z.
Proof.
  revert origin; induction ss as [|s ss IH]; intros origin W Z A B; [contradiction|].
  cbn [timetable] in W,Z; destruct W as [<-|W],Z as [<-|Z]; auto.
  - pose proof (timetable_range _ _ _ Z); unfold active,ends_at in A,B; simpl in *; lia.
  - pose proof (timetable_range _ _ _ W); unfold active,ends_at in A,B; simpl in *; lia.
  - eapply IH; eassumption.
Qed.

Lemma scheduled_actions ss : forall origin, map action (timetable origin ss)=ss.
Proof. induction ss; intros; simpl; now rewrite ?IHss. Qed.

Definition fleet_work traces := fold_right (fun ss n=>work ss+n) 0 traces.
Definition fleet_span traces := fold_right (fun ss n=>Nat.max (span ss) n) 0 traces.

Lemma fleet_max traces ss : In ss traces -> span ss<=fleet_span traces.
Proof. induction traces; simpl; intros H; [contradiction|destruct H as [<-|H]; [apply Nat.le_max_l|specialize (IHtraces H);lia]]. Qed.

Definition writes traces tick job w lane (destination : nat*nat) :=
  exists tr, nth_error traces job=Some tr /\ In w (timetable 0 tr) /\ active w tick /\
  lane<lanes (action w) /\ destination=(job,fst (write_at (action w) lane)).

Theorem dispatch_exclusive traces : Forall (Forall legal_stage) traces ->
  forall tick j k w v a b address,
  writes traces tick j w a address -> writes traces tick k v b address ->
  j=k /\ w=v /\ a=b.
Proof.
  intros L tick j k w v a b d (tr&I&W&A&LA&D) (tr'&J&V&B&LB&D').
  rewrite D in D'; injection D' as <- E; rewrite I in J; injection J as <-.
  pose proof (distinct_stages tr 0 tick w v W V A B) as Z; subst v.
  apply nth_error_In in I; apply (proj1 (Forall_forall _ _) L) in I.
  assert (M:In (action w) tr) by (rewrite <- (scheduled_actions tr 0); now apply in_map).
  apply (proj1 (Forall_forall _ _) I) in M; destruct M as [_ U]; intuition.
Qed.

Theorem dispatch_finishes traces ss w : In ss traces -> In w (timetable 0 ss) ->
  ends_at w<=fleet_span traces.
Proof. intros I W; pose proof (timetable_range _ _ _ W); pose proof (fleet_max _ _ I); lia. Qed.

Lemma fleet_work_map {A} (f:A->list stage) xs : fleet_work (map f xs)=
  fold_right (fun x n=>work (f x)+n) 0 xs.
Proof. induction xs; simpl; congruence. Qed.

Lemma fleet_bounds {A} (f:A->list stage) xs weight per bound :
  (forall x, In x xs -> Forall legal_stage (f x) /\ work (f x)<=weight x*per /\ span (f x)<=bound) ->
  Forall (Forall legal_stage) (map f xs) /\
  fleet_work (map f xs)<=fold_right (fun x n=>weight x+n) 0 xs*per /\
  fleet_span (map f xs)<=bound.
Proof.
  induction xs; simpl; intros X; [split; [constructor|lia]|].
  specialize (IHxs ltac:(intros; apply X; auto)) as [L [W T]]; specialize (X a ltac:(auto)) as [S [U D]].
  split; [constructor; auto|]; split; [nia|lia].
Qed.

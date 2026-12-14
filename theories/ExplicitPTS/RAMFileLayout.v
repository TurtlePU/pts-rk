From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMParallelFrame RAMParents RAMFrameLanes RAMAncestors
  PRAMScan PRAMProgram ClosedTarget MarkedCursor CompactMachine CompactScope CompactRecords.
Import ListNotations.

Lemma raw_form t : typeof (raw_node t)=Framing.raw /\ shape (raw_node t).
Proof. induction t;try destruct o; cbn [raw_node typeof top layout shape fst snd]; intuition congruence. Qed.
Lemma arrows_form xs : typeof (arrows_node xs)=Framing.arrows /\ shape (arrows_node xs).
Proof. induction xs as [|[p t] xs IH];cbn [arrows_node shape typeof top layout snd fst];[auto|pose proof (raw_form t);intuition congruence]. Qed.
Lemma trail_form p : typeof (trail_node p)=trail /\ shape (trail_node p).
Proof. destruct p as [t xs];cbn [trail_node shape typeof top layout fst snd];pose proof (arrows_form xs);pose proof (raw_form t);intuition congruence. Qed.
Lemma proof_form c : typeof (proof_node c)=term /\ shape (proof_node c).
Proof.
  induction c; cbn [proof_node shape typeof top layout fst snd];try destruct name;
    try match goal with B:tree |- _=>pose proof (raw_form B) end;
    repeat match goal with |- context[typeof (raw_node ?t)]=>let E:=fresh in destruct (raw_form t) as [E ?];rewrite E end;
    repeat match goal with |- context[typeof (trail_node ?t)]=>let E:=fresh in destruct (trail_form t) as [E ?];rewrite E end;
    simpl in *;intuition congruence.
Qed.
Lemma file_form f : typeof (library_node f)=Framing.library /\ shape (library_node f).
Proof. induction f;cbn [library_node shape typeof top layout fst snd];auto.
  pose proof (proof_form proof);pose proof (raw_form statement);intuition congruence. Qed.
Theorem file_offsets xs f : CompactRecords.represents xs f <-> xs=emit 0 (library_node f) [].
Proof.
  unfold CompactRecords.represents; destruct (file_form f) as [K S];split.
  - intros [H T];apply canonical_input;[exact S|rewrite K;now apply framing_exact|exact T].
  - intros ->;split;[rewrite <- K;eexists;apply emit_parses;assumption|apply emitted_tags].
Qed.

Definition increment (a:field) (t:tag) ordinal := match a,t with
  | binding, rPi|binding,rLam|binding,ePi|binding,eApp=>Nat.b2n (ordinal =? 1)
  | binding,eLam=>Nat.b2n (0 <? ordinal)
  | previous_entry,Framing.entry=>Nat.b2n (ordinal =? 0) | _,_=>0 end.
Definition retained_child t ordinal := match t with
  | ePi|eUse _=>true | eLam=>negb (ordinal =? 1) | eApp=>2 <=? ordinal
  | eCast=>ordinal =? 0 | _ => false end.
Definition position p x i:=nth i (starts (S p) (children_of x)) 0.

Lemma canonical_children xs p x : framed_region xs -> shape x -> placed xs p x ->
  forall i, i<length (children_of x) ->
  let j:=position p x i in
  parents xs j=p /\
  edge_attr binding xs j=increment binding (top x) i /\
  edge_attr previous_entry xs j=increment previous_entry (top x) i /\
  edge_attr component xs j=if retained_child (top x) i then p else j.
Proof.
  intros F S X i I;cbn zeta.
  assert (SL:forall ts z,length (starts z ts)=length ts) by (induction ts;intros;cbn;auto).
  assert (P:parents xs (position p x i)=p).
  { apply (direct _ _ _ _ F S X);unfold position;apply nth_In;now rewrite SL. }
  split;[exact P|].
  pose proof (located_head _ _ _ X) as N; pose proof (children_placed _ _ _ X) as C.
  unfold edge_attr;rewrite P,N.
  destruct x;cbn [children_of situated position starts top length] in I,C |- *;[lia|..].
  all: repeat match type of C with _ /\ _=>destruct C as [? C] end;
    repeat match goal with X:placed ?arr ?p ?y |- _ =>
      let Z:=fresh in pose proof (nonempty_size y) as Z;
      apply located_end in X end;
    repeat (destruct i as [|i]; [cbn [nth]|cbn [nth] in *;try lia]);
    try lia.
  all: unfold position; cbn [children_of starts nth]; repeat match goal with E : ends ?arr ?p = ?z |-context[ends ?arr ?p]=> rewrite E end;
    destruct t; cbn [shape layout snd] in S; try solve [exfalso;intuition discriminate]; cbn [increment retained_child earlier_weight local_weight retains];
    repeat match goal with
    | |- context[?a <? ?b]=>destruct (Nat.ltb_spec0 a b)
    | |- context[?a <=? ?b]=>destruct (Nat.leb_spec0 a b)
    | |- context[?a =? ?b]=>destruct (Nat.eqb_spec a b)
    end; cbn [Nat.b2n orb andb negb]; intuition lia.
Qed.

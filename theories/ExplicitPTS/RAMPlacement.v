From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMParents RAMParallelFrame RAMFrameLanes CompactRecords.
Import ListNotations.

Definition children_of x:=match x with leaf _ => [] | unary _ a=>[a] | binary _ a b=>[a;b]
  | ternary _ a b c=>[a;b;c] | quaternary _ a b c d=>[a;b;c;d] end.
Definition placed xs p x:=exists tail, skipn p xs=emit p x tail.
Fixpoint starts p ts := match ts with []=>[] | x::rest=>p::starts (p+nodes x) rest end.
Fixpoint serial_fields p ts tail:=match ts with []=>tail | x::rest=>emit p x (serial_fields (p+nodes x) rest tail) end.
Lemma emit_fields p x tail : emit p x tail = Cell (Some (top x)) (p+nodes x)::serial_fields (S p) (children_of x) tail.
Proof. destruct x; reflexivity. Qed.
Lemma fields_shape x : shape x -> snd (layout (top x))=map typeof (children_of x) /\ Forall shape (children_of x).
Proof. destruct x; cbn [shape top children_of map]; intuition (repeat constructor;assumption). Qed.
Lemma nonempty_size x : 0<nodes x.
Proof. destruct x;simpl;lia. Qed.
Lemma skipped_emit x : forall p xs tail, skipn p xs=emit p x tail -> skipn (p+nodes x) xs=tail.
Proof.
  induction x; intros p xs tail E; rewrite emit_fields in E;
    destruct (cursor_cons _ _ _ _ E) as [_ [W _]]; cbn [children_of serial_fields] in W; cbn [nodes];
    repeat match goal with IH: forall p xs tail, _=emit p ?x tail -> _, W: _ = emit ?p ?x ?tail |- _ =>
      apply IH in W end;
    match type of W with skipn ?p xs=tail => replace p with p in W by lia;
        match goal with |- skipn ?q xs=tail=>replace q with p by lia;exact W end end.
Qed.
Lemma located_size xs p x : placed xs p x -> p+nodes x<=length xs.
Proof.
  intros [tail E]; pose proof E as F;rewrite emit_fields in F; destruct (cursor_cons _ _ _ _ F) as [_ [_ B]].
  apply (f_equal (@length _)) in E;rewrite length_skipn,emitted_size in E;lia.
Qed.
Lemma located_head xs p x : placed xs p x -> nth_error xs p=Some (Cell (Some (top x)) (p+nodes x)).
Proof. intros [tail E]; rewrite emit_fields in E;exact (proj1 (cursor_cons _ _ _ _ E)). Qed.
Lemma located_end xs p x : placed xs p x -> ends xs p=p+nodes x.
Proof. intro X; unfold ends; now rewrite (located_head _ _ _ X). Qed.
Lemma located_header xs p x : placed xs p x -> header xs (typeof x) p=Some (p+nodes x).
Proof. intro X;apply header_spec;exists (top x);split;[now apply located_head|];split;[reflexivity|].
  pose proof (nonempty_size x);pose proof (located_size _ _ _ X);lia. Qed.

Fixpoint situated xs p ts := match ts with []=>True | x::rest=>placed xs p x /\ situated xs (p+nodes x) rest end.
Lemma siblings_placed ts : forall xs p tail, skipn p xs=serial_fields p ts tail -> situated xs p ts.
Proof.
  induction ts; intros xs p tail E; cbn [situated serial_fields] in *; [exact I|].
  split;[eexists;eassumption|];eapply IHts; eapply skipped_emit;eassumption.
Qed.
Lemma children_placed xs p x : placed xs p x -> situated xs (S p) (children_of x).
Proof.
  intros [tail E];rewrite emit_fields in E;eapply siblings_placed;apply (proj1 (proj2 (cursor_cons _ _ _ _ E))).
Qed.
Lemma located_walk xs ts : forall p, situated xs p ts ->
  children xs (map typeof ts) p=starts p ts.
Proof.
  induction ts;intros p E;cbn [children starts map situated] in *;[reflexivity|].
  destruct E as [X C]; rewrite (located_header _ _ _ X), IHts by assumption;reflexivity.
Qed.
Lemma direct xs p x j : framed_region xs -> shape x -> placed xs p x ->
  In j (starts (S p) (children_of x)) -> parents xs j=p.
Proof.
  intros F S X M; pose proof (located_walk _ _ _ (children_placed _ _ _ X)) as K.
  rewrite <- K, <- (proj1 (fields_shape _ S)) in M; eapply parent_direct_child;
    [exact F|exact (located_header _ _ _ X)|apply located_head;assumption|exact M].
Qed.

From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput CompactRecords.
Import ListNotations.

(** Absolute offsets are determined by the tag stream. This gives positional
    witnesses for reading children and their local scope in later stages. *)
Fixpoint emit (p:nat) (x:node) tail := let s:=S p in let e:=p+nodes x in
  match x with leaf t=>Cell (Some t) e::tail
  | unary t a=>Cell (Some t) e::emit s a tail
  | binary t a b=>Cell (Some t) e::emit s a (emit (s+nodes a) b tail)
  | ternary t a b c=>Cell (Some t) e::emit s a (emit (s+nodes a) b (emit (s+nodes a+nodes b) c tail))
  | quaternary t a b c d=>Cell (Some t) e::emit s a (emit (s+nodes a) b
    (emit (s+nodes a+nodes b) c (emit (s+nodes a+nodes b+nodes c) d tail)))
  end.
Lemma emitted_tags x : forall p tail, map code (emit p x tail)=spell x (map code tail).
Proof. induction x; intros;cbn [emit spell map code]; rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma emitted_size x : forall p tail, length (emit p x tail)=nodes x+length tail.
Proof. induction x; intros;cbn [emit length nodes]; rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;lia. Qed.
Definition top x:=match x with leaf t|unary t _|binary t _ _|ternary t _ _ _|quaternary t _ _ _ _=>t end.
Definition typeof x:=fst (layout (top x)).
Fixpoint shape x := match x with
  | leaf t=>snd (layout t)=[]
  | unary t a=>snd (layout t)=[typeof a] /\ shape a
  | binary t a b=>snd (layout t)=[typeof a;typeof b] /\ shape a /\ shape b
  | ternary t a b c=>snd (layout t)=[typeof a;typeof b;typeof c] /\ shape a /\ shape b /\ shape c
  | quaternary t a b c d=>snd (layout t)=[typeof a;typeof b;typeof c;typeof d] /\ shape a /\ shape b /\ shape c /\ shape d end.
Lemma emit_parses x : shape x -> forall p tail, parses (typeof x) p (emit p x tail) (p+nodes x) tail.
Proof.
  induction x; cbn [shape]; intros S p tail;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  cbn [emit]; apply parse_node; try reflexivity.
  all: match goal with E: snd (layout _) = _ |- _ => rewrite E end;
    repeat (eapply parse_cons; [solve [eauto]|]); cbn [nodes].
  all: match goal with |- parse_children [] ?i ?xs ?j ?xs => replace j with i by lia;constructor end.
Qed.

Lemma parse_unique :
 (forall k p xs stop tail, parses k p xs stop tail -> forall ys last rest,
  parses k p ys last rest -> map code xs=map code ys ->
  exists pre, xs=pre++tail /\ ys=pre++rest /\ stop=last /\ map code tail=map code rest) /\
 (forall ks p xs stop tail, parse_children ks p xs stop tail -> forall ys last rest,
  parse_children ks p ys last rest -> map code xs=map code ys ->
  exists pre, xs=pre++tail /\ ys=pre++rest /\ stop=last /\ map code tail=map code rest).
Proof.
  apply parse_ind.
  - intros k p t stop xs ys K P IH input last rest H T; inversion H;subst.
    cbn [map code] in T; injection T as <- E.
    match goal with J:parse_children _ _ _ _ rest |- _=>destruct (IH _ _ _ J E) as [pre [L [M [Z Y]]]] end.
    subst;exists (Cell (Some t) last::pre);auto.
  - intros p xs ys last rest H E;inversion H;subst;exists [];auto.
  - intros k ks p xs mid ys stop zs P IH Q J input last rest H T; inversion H;subst.
    match goal with F:parses _ _ input _ _ |- _=>destruct (IH _ _ _ F T) as [a [A [B [C D]]]] end.
    subst mid; match goal with F:parse_children _ _ _ _ rest |- _=>destruct (J _ _ _ F D) as [b [E [G [L M]]]] end.
    exists (a++b);subst;rewrite !app_assoc;auto.
Qed.
Theorem canonical_input xs x : shape x -> framed (typeof x) xs=true -> map code xs=spell x [] -> xs=emit 0 x [].
Proof.
  intros S H T; apply framing_exact in H as [stop P].
  pose proof (emit_parses x S 0 []) as Q; assert (E:map code xs=map code (emit 0 x [])) by (now rewrite emitted_tags).
  destruct (proj1 parse_unique _ _ _ _ _ P _ _ _ Q E) as [l [U [V _]]];congruence.
Qed.

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols Unification Machine.
From PTSrk.MM0Compiler.Binary Require Emit Depth Calibration.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.

(** Ghost keys name the actual allocated nodes in chronological order. *)
Record arena := Arena { keys : list term; pool : list Unification.node; slots : list item }.
Definition at_key w t p := nth_error (keys w) p = Some t.
Definition meaning_of := Calibration.interpret (fun _ => EZ).
Definition load w st cs rs := State st (slots w) (pool w) cs rs.

Record coherent (s : Emit.script) (w : arena) : Prop := {
  unique_keys : NoDup (keys w);
  same_count : length (keys w) = length (pool w);
  heap_count : Emit.next_slot s = length (slots w);
  indexed : forall t p, at_key w t p ->
      exists k, Emit.lookup Raw.equal t (Emit.terms s) = Some k;
  cached : forall t k, Emit.lookup Raw.equal t (Emit.terms s) = Some k ->
      exists p, at_key w t p /\ nth_error (slots w) k = Some (expr p);
  physical : forall t p, at_key w t p -> exists id xs ps v,
      t = Raw.node id xs /\ nth_error (pool w) p = Some (Node id ps v) /\
      Forall2 (at_key w) xs ps /\ meaning_of t = Some v
}.

Definition extends (u v : arena) := exists ks ns hp,
  keys v = keys u ++ ks /\ pool v = pool u ++ ns /\ slots v = slots u ++ hp.

Lemma extends_refl w : extends w w.
Proof. exists [],[],[]; now rewrite !app_nil_r. Qed.
Lemma extends_trans a b c : extends a b -> extends b c -> extends a c.
Proof. intros [k [n [h [K [N H]]]]] [k' [n' [h' [K' [N' H']]]]].
  exists (k++k'),(n++n'),(h++h'); now rewrite K',N',H',K,N,H,!app_assoc. Qed.

Lemma nth_grow {A} (xs ys:list A) n x : nth_error xs n = Some x ->
  nth_error (xs++ys) n = Some x.
Proof. intro H; rewrite nth_error_app1; auto. apply nth_error_Some; congruence. Qed.
Lemma key_grow a b t p : extends a b -> at_key a t p -> at_key b t p.
Proof. intros [k [n [h [K H]]]] E. unfold at_key in *; rewrite K; now apply nth_grow. Qed.

Lemma grow_list {A B} (R S:A->B->Prop) xs ys :
  (forall x y, R x y -> S x y) -> Forall2 R xs ys -> Forall2 S xs ys.
Proof. intros F H; induction H; constructor; auto. Qed.

Lemma key_unique s w t p q : coherent s w -> at_key w t p -> at_key w t q -> p=q.
Proof. intros C A B. eapply (proj1 (NoDup_nth_error _) (unique_keys _ _ C) p q).
  - apply nth_error_Some; congruence.
  - congruence.
Qed.

Definition segment s s' w w' st st' cs rs cs' rs' := exists ops,
  Emit.reversed s' = rev ops ++ Emit.reversed s /\
  Machine.run ops (load w st cs rs) = Some (load w' st' cs' rs').

Lemma idle s w st cs rs : segment s s w w st st cs rs cs rs.
Proof. exists []; auto. Qed.
Lemma run_app xs ys a b : Machine.run xs a = Some b ->
  Machine.run (xs++ys) a = Machine.run ys b.
Proof. revert a; induction xs as [|i xs IH]; intros a H; cbn in H|-*.
  - now injection H as ->.
  - destruct (execute i a); cbn in H|-*; [now apply IH|discriminate].
Qed.
Lemma compose s t u w v z a b c cs rs ds ss es ts :
  segment s t w v a b cs rs ds ss -> segment t u v z b c ds ss es ts ->
  segment s u w z a c cs rs es ts.
Proof. intros [xs [X F]] [ys [Y G]]. exists (xs++ys); split.
  - now rewrite rev_app_distr, <-app_assoc, <-X, <-Y.
  - now rewrite (run_app _ _ _ _ F).
Qed.
Lemma single s t w v a b cs rs ds ss cmd :
  Emit.reversed t = cmd::Emit.reversed s ->
  execute cmd (load w a cs rs) = Some (load v b ds ss) ->
  segment s t w v a b cs rs ds ss.
Proof. intros E F; exists [cmd]; split; auto. cbn [run]; now rewrite F. Qed.

Lemma read_objects s w xs ps es : coherent s w -> Forall2 (at_key w) xs ps ->
  Forall2 (fun t e => meaning_of t = Some (object e)) xs es ->
  objects (pool w) ps = Some es.
Proof. intros C L; revert es; induction L as [|x p xs ps K L IH]; intros es E;
  inversion E as [|y e ys rest Eq Er]; subst; [reflexivity|].
  destruct (physical _ _ C _ _ K) as [id [args [ptrs [v [_ [N [_ M]]]]]]].
  rewrite Eq in M; injection M as <-. cbn [objects]; unfold object_at; rewrite N;
  cbn [bind]; now rewrite (IH _ Er).
Qed.

Lemma pop_order {X} (tag:X->item) (get:item->option X) :
  (forall x, get (tag x)=Some x) -> forall xs tail acc,
  pop_args get (length xs) (rev (map tag xs) ++ tail) acc = Some (xs++acc,tail).
Proof. intro F; intro xs; induction xs using rev_ind; intros tail acc.
  - reflexivity.
  - rewrite map_app,rev_app_distr,length_app; cbn [map rev app length].
    rewrite Nat.add_1_r. cbn [pop_args]; rewrite F; cbn [bind]. rewrite IHxs,<-app_assoc; reflexivity.
Qed.

Inductive prepared : term -> Prop :=
| ready_node id xs es v : Forall prepared xs ->
    Forall2 (fun t e => meaning_of t = Some (object e)) xs es ->
    expansion id es = Some v -> prepared (Raw.node id xs).

Lemma node_meaning id xs es v :
  Forall2 (fun t e => meaning_of t=Some (object e)) xs es ->
  expansion id es = Some v -> meaning_of (Raw.node id xs) = Some v.
Proof. intros H V; unfold expansion in V; destruct (arguments_sorted [] es (inputs id)); [|discriminate].
  unfold meaning_of; cbn [Calibration.interpret].
  assert ((fix args xs := match xs with [] => Some [] | x::rest =>
    match meaning_of x,args rest with Some (object e),Some es => Some (e::es) | _,_ => None end end) xs = Some es).
  { clear V; induction H; [reflexivity|]; cbn; fold meaning_of; now rewrite H, IHForall2. }
  fold meaning_of. now rewrite H0.
Qed.

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Arith.Wf_nat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Machine Symbols Unification Arena.
From PTSrk.MM0Compiler.Binary Require Emit Depth.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.

Definition saved t id s := Emit.Script ((17%N,id)::Emit.reversed s) (S (Emit.next_slot s))
  ((t,Emit.next_slot s)::Emit.terms s) (Emit.proofs s).
Definition allocate t id ps v w := Arena (keys w ++ [t]) (pool w ++ [Node id ps v])
  (slots w ++ [expr (length (pool w))]).
Lemma appended {A} (xs:list A) x n y : nth_error (xs++[x]) n=Some y ->
  nth_error xs n=Some y \/ n=length xs /\ y=x.
Proof. destruct (Nat.lt_ge_cases n (length xs)) as [L|L].
  - rewrite nth_error_app1 by auto; auto.
  - rewrite nth_error_app2 by auto. destruct (n-length xs) as [|k] eqn:E;
    [cbn; intros [= <-]; right; split; auto; lia|destruct k; discriminate].
Qed.
Lemma last_index {A} (xs:list A) x : nth_error (xs++[x]) (length xs)=Some x.
Proof. now rewrite nth_error_app2, Nat.sub_diag. Qed.

Lemma fresh s w t : coherent s w -> Emit.lookup Raw.equal t (Emit.terms s)=None -> ~In t (keys w).
Proof. intros C E [p P]%In_nth_error. destruct (indexed _ _ C _ _ P) as [k K]; congruence. Qed.

Lemma allocated s w id xs ps v : coherent s w -> ~In (Raw.node id xs) (keys w) ->
  Forall2 (at_key w) xs ps -> meaning_of (Raw.node id xs)=Some v ->
  coherent (saved (Raw.node id xs) id s) (allocate (Raw.node id xs) id ps v w).
Proof.
  set (t:=Raw.node id xs). intros C F L V.
  assert (G: extends w (allocate t id ps v w)) by (eexists _,_,_; repeat split; reflexivity).
  constructor; cbn [saved allocate keys pool slots Emit.terms Emit.next_slot].
  - apply NoDup_app; repeat split.
    + exact (unique_keys _ _ C).
    + constructor; [intro B; inversion B|constructor].
    + intros x X [E|[]]; subst; auto.
  - rewrite !length_app,(same_count _ _ C); auto.
  - rewrite length_app,(heap_count _ _ C); cbn; lia.
  - intros u p P; apply appended in P as [P|[-> ->]].
    + destruct (indexed _ _ C _ _ P) as [k K]. cbn [Emit.lookup].
      destruct (Raw.equal u t); eauto.
    + cbn [Emit.lookup]; rewrite Raw.equal_refl; eauto.
  - intros u k; cbn [Emit.lookup]. destruct (Raw.equal u t) eqn:E.
    + apply Raw.equal_sound in E; subst. intros [= <-]. exists (length (pool w)).
      split; [unfold at_key; cbn; rewrite <- (same_count _ _ C); apply last_index|
        rewrite (heap_count _ _ C); apply last_index].
    + intro A; destruct (cached _ _ C _ _ A) as [p [P K]]. exists p; split.
      * exact (key_grow _ _ _ _ G P).
      * now apply nth_grow.
  - intros u p P; apply appended in P as [P|[-> ->]].
    + destruct (physical _ _ C _ _ P) as [j [ys [qs [a [E [N [B M]]]]]]].
      exists j,ys,qs,a; repeat split; auto.
      * now apply nth_grow.
      * eapply grow_list; [|exact B]; eauto using key_grow.
    + exists id,xs,ps,v; repeat split; auto.
      * cbn; rewrite (same_count _ _ C); apply last_index.
      * eapply grow_list; [|exact L]; eauto using key_grow.
Qed.

Lemma build s w id xs ps es v st cs rs :
  coherent s w -> Forall2 (at_key w) xs ps ->
  Forall2 (fun t e => meaning_of t=Some (object e)) xs es ->
  expansion id es=Some v ->
  segment s (saved (Raw.node id xs) id s) w (allocate (Raw.node id xs) id ps v w)
    (rev (map expr ps)++st) (expr (length (pool w))::st) cs rs cs rs.
Proof.
  intros C K M V. assert (L : length (inputs id)=length ps).
  { unfold expansion in V. destruct (arguments_sorted [] es (inputs id)) eqn:E; [|discriminate].
    apply arguments_sorted_exact,Forall2_length in E; apply Forall2_length in K,M; lia. }
  apply single with (cmd:=(17%N,id)); [reflexivity|].
  unfold execute; unfold build_term; cbn [load stack heap nodes rows results]; rewrite L.
  rewrite (pop_order expr ptr (fun p=>eq_refl) ps st []),app_nil_r; cbn [bind].
  rewrite (read_objects _ _ _ _ _ C K M); cbn [bind]; now rewrite V.
Qed.

Definition limited w z n := extends w z /\
  forall x, In x (keys z) -> ~In x (keys w) -> Depth.weight x <= n.
Lemma unchanged w n : limited w w n.
Proof. split; [apply extends_refl|tauto]. Qed.
Lemma raw_dec (x y:term) : {x=y}+{x<>y}.
Proof. destruct (Raw.equal x y) eqn:E; [left; now apply Raw.equal_sound|right; intros ->; rewrite Raw.equal_refl in E; discriminate]. Qed.
Lemma join w v z m n : limited w v m -> limited v z n -> limited w z (Nat.max m n).
Proof. intros [G A] [H B]; split; [eapply extends_trans; eauto|].
  intros x X F. destruct (in_dec raw_dec x (keys v)) as [Y|Y].
  - eapply Nat.le_trans; [eapply A; eauto|apply Nat.le_max_l].
  - eapply Nat.le_trans; [eapply B; eauto|apply Nat.le_max_r].
Qed.

Lemma emit_coherent op arg s w : coherent s w -> coherent (Emit.emit op arg s) w.
Proof. intros []; constructor; assumption. Qed.

Definition emitted t s w st cs rs := exists s' z p,
  Emit.expression t s = Some s' /\ coherent s' z /\ limited w z (Depth.weight t) /\
  at_key z t p /\ Emit.proofs s' = Emit.proofs s /\
  segment s s' w z st (expr p::st) cs rs cs rs.

Lemma sequence xs : (forall x, In x xs -> forall s w st cs rs,
  coherent s w -> emitted x s w st cs rs) ->
  forall s w st cs rs, coherent s w -> exists s' z ps,
  Emit.expressions xs s=Some s' /\ coherent s' z /\
  limited w z (Depth.maximum (map Depth.weight xs)) /\ Forall2 (at_key z) xs ps /\
  Emit.proofs s'=Emit.proofs s /\ segment s s' w z st (rev (map expr ps)++st) cs rs cs rs.
Proof.
  induction xs as [|x xs IH]; intros A s w st cs rs C.
  - exists s,w,[]; split; [reflexivity|]. split; [exact C|]. split; [apply unchanged|]. split; [constructor|]. split; [reflexivity|apply idle].
  - destruct (A x (or_introl eq_refl) s w st cs rs C) as [s1 [w1 [p [W [C1 [G [K [P R]]]]]]]].
    destruct (IH (fun a h=>A a (or_intror h)) s1 w1 (expr p::st) cs rs C1)
      as [s2 [w2 [ps [Ws [C2 [Gs [Ks [Ps Rs]]]]]]]].
    exists s2,w2,(p::ps); split; [cbn [Emit.expressions]; now rewrite W|].
    split; [exact C2|]. split; [exact (join _ _ _ _ _ G Gs)|].
    split; [constructor; auto; eapply key_grow; [exact (proj1 Gs)|exact K]|].
    split; [congruence|]. cbn [map rev]; rewrite <-app_assoc; eapply compose; eauto.
Qed.

Theorem expression t : prepared t -> forall s w st cs rs, coherent s w -> emitted t s w st cs rs.
Proof.
  induction t as [t IH] using (well_founded_induction (well_founded_ltof _ Depth.weight)).
  intros T s w st cs rs C. inversion T as [id xs es v P M E]; subst.
  unfold emitted. cbn [Emit.expression].
  destruct (Emit.lookup Raw.equal (Raw.node id xs) (Emit.terms s)) as [k|] eqn:Q.
  - destruct (cached _ _ C _ _ Q) as [p [K H]]. exists (Emit.reference k s),w,p.
    split; [reflexivity|]. split; [now apply emit_coherent|]. split; [apply unchanged|].
    split; [exact K|]. split; [reflexivity|]. apply single with (cmd:=(18%N,N.of_nat k)); [reflexivity|].
    unfold execute; cbn [load heap]; now rewrite Nat2N.id,H.
  - destruct (sequence xs (fun x X => IH x (Depth.child id xs x X) (proj1 (Forall_forall _ _) P _ X))
      s w st cs rs C) as [s1 [w1 [ps [W [C1 [G [K [Pr R]]]]]]]].
    fold Emit.expressions. rewrite W. set (t:=Raw.node id xs) in *.
    assert (F : ~In t (keys w1)).
    { intro B; pose proof (proj2 G t B (fresh _ _ _ C Q)).
      change (Depth.head id + Depth.maximum (map Depth.weight xs) <= Depth.maximum (map Depth.weight xs)) in H; pose proof (Depth.positive_head id); lia. }
    set (z:=allocate t id ps v w1). exists (saved t id s1),z,(length (pool w1)).
    split; [reflexivity|]. split; [eapply allocated; eauto using node_meaning|].
    split.
    + split; [eapply extends_trans; [exact (proj1 G)|eexists _,_,_; repeat split; reflexivity]|].
      intros u U B. unfold z,allocate in U; cbn in U; apply in_app_or in U as [U|[<-|[]]].
      * pose proof (proj2 G u U B); unfold t; cbn [Depth.weight]; lia.
      * lia.
    + split; [unfold at_key,z; cbn; rewrite <-(same_count _ _ C1); apply last_index|].
      split; [exact Pr|]. eapply compose; [exact R|]; eapply build; eauto.
Qed.
Print Assumptions expression.

From Stdlib Require Import List PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import TheoremFile.
From PTSrk.ExplicitPTS Require CompactRefinement.
From PTSrk.MM0Compiler.Explicit Require StockRelease ConversionWire Symbolic Sharing Mixed.
Import ListNotations.
Local Abbreviation abs := CompactRefinement.absolute.
Local Abbreviation arr i := (Sharing.arr (var i) (var i)).
Record buffer := Buffer { count:nat; lib:file count; mark:Fin count->option nat;
  stream:list ConversionWire.entry; emitted:StockRelease.written lib mark stream }.
Definition initial := Buffer _ _ _ _ StockRelease.empty.
Definition measure b : list ConversionWire.entry := stream b.
Definition numbered b k := Buffer _ _ _ _ (StockRelease.number _ _ _ k (emitted b)).
Definition tagged b k := Buffer _ _ _ _ (StockRelease.tag _ _ _ k (emitted b)).
Definition ident b i k (H:mark b i=Some k) := Buffer _ _ _ _ (StockRelease.identity _ _ _ i k (emitted b) H).
Definition cite b i j k (H:mark b i=Some k) (E:Context.index (signature (lib b)) j=arr i) :=
  Buffer _ _ _ _ (StockRelease.citation _ _ _ j i k (emitted b) H E).
Record banks b := Banks {
  names:nat->option (Fin (count b)); transports:nat->option (Fin (count b)*Fin (count b));
  named:forall k i,names k=Some i -> mark b i=Some k;
  reusable:forall k i j,transports k=Some (i,j) -> names k=Some i /\ Context.index (signature (lib b)) j=arr i }.
Arguments names {b}. Arguments transports {b}. Arguments named {b}. Arguments reusable {b}.
Definition blank b : banks b.
Proof. refine (Banks b (fun _=>None) (fun _=>None) _ _); discriminate. Defined.
Definition put {X} (m:nat->option X) k v a := if Nat.eqb a k then Some v else m a.
Definition promote {g} (p:Fin g*Fin g) := (fsucc (fst p),fsucc (snd p)).
Definition extend b (B:banks b) (c:compact (count b) (count b)) T v w
  (E:StockRelease.written (entry (lib b) c T) (fin_match v (mark b)) w) : banks (Buffer _ _ _ w E).
Proof.
  refine (Banks (Buffer _ _ _ w E) (fun k=>option_map fsucc (names B k))
    (fun k=>option_map promote (transports B k)) _ _).
  - intros k i. destruct (names B k) as [j|] eqn:J; cbn; try discriminate. intros [= <-];now apply (named B).
  - intros k i j. destruct (transports B k) as [[p q]|] eqn:J; cbn;try discriminate.
    intros [= <- <-]; destruct (reusable B _ _ _ J) as [N Tq];rewrite N;split;[reflexivity|].
    change (shift (Context.index (signature (lib b)) q)=arr (fsucc p)); now rewrite Tq,Sharing.shift_arr.
Defined.
Definition add_name b (B:banks b) k (missing:names B k=None) : banks (tagged b k).
Proof.
  pose (C:=extend b B _ _ _ _ (emitted (tagged b k))).
  refine (Banks (tagged b k) (fun a=>put (names C) k fzero a) (transports C) _ _).
  - intros a i;unfold put;destruct (Nat.eqb_spec a k) as [->|];[intros [= <-];reflexivity|apply named].
  - intros a i j H;destruct (reusable C _ _ _ H) as [N T];unfold put.
    destruct (Nat.eqb_spec a k) as [->|];[|auto]. cbn in N;rewrite missing in N;discriminate.
Defined.
Definition add_port b (B:banks b) i k (H:mark b i=Some k) (N:names B k=Some i) (sharing:bool) : banks (ident b i k H).
Proof.
  pose (C:=extend b B _ _ _ _ (emitted (ident b i k H))).
  refine (Banks (ident b i k H) (names C) (if sharing:bool then fun a=>put (transports C) k (fsucc i,fzero) a else transports C) (named C) _).
  intros a j p;destruct sharing;[|apply reusable]. unfold put;destruct (Nat.eqb_spec a k) as [->|];[|apply reusable].
  intros [= <- <-];split;[cbn;rewrite N;reflexivity|].
  change (shift (arr i)=arr (fsucc i));now rewrite Sharing.shift_arr.
Defined.
Definition choose_port b (B:banks b) k i (N:names B k=Some i) (keep:bool)
  (slot:option (Fin (count b)*Fin (count b)))
  (valid:forall j p,slot=Some (j,p)->names B k=Some j /\ Context.index (signature (lib b)) p=arr j) : {r:buffer & banks r}.
Proof.
  pose proof (named B _ _ N) as H. destruct keep.
  - destruct slot as [[j p]|].
    + refine (existT _ (cite b j p k (named B _ _ (proj1 (valid j p eq_refl))) (proj2 (valid j p eq_refl))) _).
      apply (extend b B).
    + exact (existT _ _ (add_port b B i k H N true)).
  - exact (existT _ _ (add_port b B i k H N false)).
Defined.
Definition close_gate b B k i N keep := choose_port b B k i N keep (transports B k) (reusable B k).
Definition choose_name b (B:banks b) a (keep:bool) (slot:option (Fin (count b))) (N:names B a=slot) : {r:buffer & banks r}.
Proof.
  destruct slot as [i|];[exact (close_gate b B a i N keep)|].
  refine (close_gate (tagged b a) (add_name b B a N) a fzero _ keep).
  cbn [add_name names put];unfold put;now rewrite Nat.eqb_refl.
Defined.
Inductive request := field (n:nat) | compare (shared:bool) (left right:nat) | reset.
Definition compatible r := match r with compare _ a b=>a=b | _=>True end.
Definition advance b (B:banks b) r : compatible r -> {s:buffer & banks s}.
Proof.
  destruct r as [n|keep a b'|];intro C.
  - refine (existT _ (numbered b n) _);apply (extend b B).
  - exact (choose_name b B a keep (names B a) eq_refl).
  - exact (existT _ b (blank b)).
Defined.
Fixpoint assemble b (B:banks b) rs (ok:Forall compatible rs) {struct rs} : buffer :=
  match rs as xs return Forall compatible xs->buffer with
  | []=>fun _=>b | r::tl=>fun H=>let '(existT _ next cache):=advance b B r (Forall_inv H) in
                                  assemble next cache tl (Forall_inv_tail H) end ok.
Definition compile rs ok := assemble initial (blank initial) rs ok.
Theorem total rs ok : checked_file (lib (compile rs ok)).
Proof. apply (proj2 (StockRelease.checked _ _ _ (emitted _))). Qed.

(** A checker can use arbitrary proof bodies at a demanded port. Every such
    proof still distinguishes unequal labels. Reflexive source comparisons
    always have a checked representative. *)
Theorem link_complete a : Symbolic.linked a a.
Proof.
  set (b:=tagged initial a). assert (H:mark b fzero=Some a) by reflexivity.
  exists (count b),(lib b),(mark b),(Symbolic.port_code fzero),fzero,fzero.
  pose proof (StockRelease.checked _ _ _ (emitted b)) as [M C]; split;[exact M|];split;[exact H|];split;[exact H|].
  eapply Symbolic.matching_port_checks; eauto.
Qed.
Inductive extends {g} (F:file g) : forall {h},file h->Prop :=
| here : extends F F
| later {h} (K:file h) c T : extends F K -> extends F (entry K c T).
Lemma trans {g h k} (F:file g) (H:file h) (K:file k) : extends F H -> extends H K -> extends F K.
Proof. intros A B;induction B;auto using later. Qed.
Lemma prefix_checked {g h} (F:file g) (K:file h) : extends F K -> checked_file K -> checked_file F.
Proof. induction 1;cbn;intuition. Qed.
Definition in_file {h} (K:file h) a b := exists g (F:file g) m c i j,
  extends (entry F c (Sharing.arr (var i) (var j))) K /\ Symbolic.marked F m /\ m i=Some a /\ m j=Some b.
Lemma in_larger {g h} (F:file g) (K:file h) a b : extends F K -> in_file F a b -> in_file K a b.
Proof. intros X (j & H & m & c & s & t & E & D);exists j,H,m,c,s,t;split;auto;eapply trans;eauto. Qed.
Lemma checked_link {h} (K:file h) a b : checked_file K -> in_file K a b -> Symbolic.linked a b.
Proof. intros C (g & F & m & c & i & j & E & M & A & B).
  exists g,F,m,c,i,j;repeat split;auto; exact (proj2 (prefix_checked _ _ E C)) || exact (proj1 (prefix_checked _ _ E C)).
Qed.
Definition observed {g} (F:file g) r := match r with compare _ a b=>in_file F a b | _=>True end.
Lemma port_seen b i k c (N:mark b i=Some k) :
  in_file (entry (lib b) c (arr i)) k k.
Proof. exists (count b),(lib b),(mark b),c,i,i;split;[constructor|].
  pose proof (StockRelease.checked _ _ _ (emitted b)) as [M _];auto.
Qed.
Lemma close_effect b (B:banks b) a i (N:names B a=Some i) keep :
  let c:=projT1 (close_gate b B a i N keep) in
  extends (lib b) (lib c) /\ in_file (lib c) a a /\ length (stream c)=S (length (stream b)).
Proof.
  unfold close_gate; generalize (reusable B a);generalize (transports B a); intros slot K.
  destruct keep;[destruct slot as [[j p]|]|];cbn [choose_port projT1].
  all:split;[constructor;constructor|];split;[apply port_seen; eapply named;first [exact N|exact (proj1 (K j p eq_refl))]|cbn;rewrite length_app;cbn;lia].
Qed.
Lemma one_step b (B:banks b) r H : let c:=projT1 (advance b B r H) in
  extends (lib b) (lib c) /\ observed (lib c) r /\ length (stream c)<=length (stream b)+2.
Proof.
  destruct r as [n|keep a b'|];cbn [compatible] in H.
  - cbn;split;[constructor;constructor|]. rewrite length_app;cbn;auto with arith.
  - subst b';cbn [advance observed].
    assert (K:forall slot (N:names B a=slot), let d:=projT1 (choose_name b B a keep slot N) in
      extends (lib b) (lib d) /\ in_file (lib d) a a /\ length (stream d)<=length (stream b)+2).
    { intros [i|] N;cbn [choose_name].
      - destruct (close_effect b B a i N keep) as [X [A L]]; split;[exact X|split;[exact A|lia]].
      - match goal with |- context[close_gate ?d ?C ?a ?j ?E ?k] =>
          destruct (close_effect d C a j E k) as [X [A L]] end.
        split;[eapply trans;[apply later,here|exact X]|];split;auto.
        rewrite L. change (S (length (stream b++[ConversionWire.fresh]))<=length (stream b)+2); rewrite length_app;cbn;lia. }
    exact (K _ eq_refl).
  - cbn;split;[constructor|auto with arith].
Qed.
Theorem one_file b (B:banks b) rs H : let c:=assemble b B rs H in
  extends (lib b) (lib c) /\ Forall (observed (lib c)) rs /\ length (stream c)<=length (stream b)+2*length rs.
Proof.
  revert b B H;induction rs as [|r tl IH]; intros b B H;cbn [assemble length].
  - split;[constructor|split;[constructor|lia]].
  - pose proof (one_step b B r (Forall_inv H)) as E.
    destruct (advance b B r (Forall_inv H)) as [d C];cbn [projT1] in E.
    destruct E as [X [O L]],(IH d C (Forall_inv_tail H)) as [Y [P J]].
    split;[eapply trans;eauto|split;[constructor;auto|lia]]. destruct r;cbn in *;auto;eapply in_larger;eauto.
Qed.
Print Assumptions one_file.
Print Assumptions total.
Print Assumptions link_complete.

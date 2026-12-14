(** The addresses in a flattened proof are preorder addresses. Check the
    address discipline on an arbitrary table, including open and cyclic ones. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From DirectWindow Require Import Sheet Ports.
Import ListNotations.
Definition writes j (w:wire) := Nat.eqb (snd w) j.
Definition row_at (ws:list wire) j :=
 match find (writes j) ws with
 | Some w=>fst w | None=>[j] end.
Definition later n j args :=
 forallb (fun i=>(j <? i) && (i <? n)) args.
Definition scan n ws := forallb (fun j=>later n j (row_at ws j)) (seq 0 n).
Lemma reports ws j :
 In (row_at ws j,j) ws \/ row_at ws j=[j].
Proof.
 unfold row_at. destruct(find (writes j) ws) as [[args i]|] eqn:e;[left|now right].
 apply find_some in e as [used ok];unfold writes in ok;simpl in ok;apply Nat.eqb_eq in ok;now subst i.
Qed.
Lemma issued ws j : In j (map (@snd _ _) ws) -> In (row_at ws j,j) ws.
Proof.
 intros occurs;unfold row_at;destruct(find (writes j) ws)as [[args i]|]eqn:e.
 - apply find_some in e as [used ok];unfold writes in ok;simpl in ok;apply Nat.eqb_eq in ok;now subst i.
 - apply in_map_iff in occurs as [[args i] [same used]];simpl in same;subst i.
   pose proof(find_none _ _ e (args,j) used)as bad;unfold writes in bad;simpl in bad;now rewrite Nat.eqb_refl in bad.
Qed.
Lemma outputs {q}(p:sheet q) : forall j,map (@snd _ _) (layout p j)=seq j (length(labels p)).
Proof.
 induction p;intros j;cbn [layout labels length map snd here seq];rewrite ?map_app,?IHp,?IHp1,?IHp2,?IHp3,?length_app;f_equal;
 repeat rewrite seq_app;f_equal;try f_equal;try lia.
Qed.
Lemma nonempty {q}(p:sheet q) : 0<length(labels p).
Proof. destruct p;simpl;lia. Qed.
Definition inside j n (w:wire) :=
 j<=snd w /\ snd w<j+n /\ (forall i,In i(fst w)->snd w<i<j+n).
Lemma weaken j n j' n' w : j'<=j -> j+n<=j'+n' -> inside j n w -> inside j' n' w.
Proof. unfold inside;intuition;try specialize(H3 _ H2);firstorder lia. Qed.
Lemma span {q}(p:sheet q) : forall j w,In w(layout p j)->inside j (length(labels p)) w.
Proof.
 induction p;intros j w mem;cbn [layout] in mem;cbn [labels length];rewrite ?length_app;
 destruct mem as [<-|tail].
 all: try match goal with p:sheet _ |- _ => pose proof(nonempty p) end.
 all: try match goal with p:sheet _, r:sheet _ |- _ => pose proof(nonempty p);pose proof(nonempty r) end.
 all: try match goal with p:sheet _, r:sheet _, t:sheet _ |- _ => pose proof(nonempty p);pose proof(nonempty r);pose proof(nonempty t) end.
 all: try solve [unfold inside,here;simpl;repeat split;intros;intuition (subst;lia)].
 - contradiction.
 - eapply weaken;[| |exact(IHp _ _ tail)];lia.
 - apply in_app_iff in tail as [l|r];[specialize(IHp1 _ _ l)|specialize(IHp2 _ _ r)];solve [ eapply weaken;[| |eassumption];lia ].
 - apply in_app_iff in tail as [l|rest];[|apply in_app_iff in rest as [m|r]];
   [specialize(IHp1 _ _ l)|specialize(IHp2 _ _ m)|specialize(IHp3 _ _ r)];solve [eapply weaken;[| |eassumption];lia].
Qed.
Theorem closed_sheet {q}(p:sheet q) : scan (length(labels p))(layout p 0)=true.
Proof.
 unfold scan;apply forallb_forall;intros j listed.
 pose proof listed as present;rewrite <- (outputs p 0) in present;apply issued in present.
 pose proof(span _ _ _ present)as [_ [_ after]].
 unfold later;apply forallb_forall;intros i used;specialize(after i used);cbn in after;apply Bool.andb_true_iff;split;apply Nat.ltb_lt;lia.
Qed.
Print Assumptions closed_sheet.

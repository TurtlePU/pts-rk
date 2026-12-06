(** Postulate only single, genuine rule instances at the visited sequents.
    The input of a rule points to the exact conclusion of each of its children. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From DirectWindow Require Import Window Replay Sequent Rule Proposition.
Import E ListNotations.
Inductive sheet : sequent -> Type :=
| zero q : instance [] q -> sheet q
| one q a : instance [a] q -> sheet a -> sheet q
| two q a b : instance [a;b] q -> sheet a -> sheet b -> sheet q
| three q a b c : instance [a;b;c] q -> sheet a -> sheet b -> sheet c -> sheet q.
Definition compile G a (d:A.derives G a) : sheet (G,a).
Proof.
 induction d.
 - apply zero,hyp;assumption.
 - apply zero,ax;assumption.
 - refine(one _ _ _ IHd);apply wk;assumption.
 - refine(one _ _ _ IHd);apply ren.
 - refine(one _ _ _ IHd);apply ii.
 - refine(two _ _ _ _ IHd1 IHd2);apply ie.
 - refine(two _ _ _ _ IHd1 IHd2);apply ai.
 - refine(one _ _ _ IHd);apply al.
 - refine(one _ _ _ IHd);apply ar.
 - refine(one _ _ _ IHd);apply ol.
 - refine(one _ _ _ IHd);apply ore.
 - refine(three _ _ _ _ _ IHd1 IHd2 IHd3);apply oe.
 - refine(one _ _ _ IHd);apply fe.
 - apply zero,lem.
 - refine(one _ _ _ IHd);apply ui.
 - refine(one _ _ _ IHd);apply ue.
 - refine(one _ _ _ IHd);apply ei.
 - refine(two _ _ _ _ IHd1 IHd2);apply ee.
 - apply zero,eqr.
 - refine(two _ _ _ _ IHd1 IHd2);apply eqs.
Defined.
Fixpoint labels {q} (p:sheet q) : list sequent := q::
 match p with zero _ _=>[]|one _ _ _ l=>labels l|two _ _ _ _ l r=>labels l++labels r
 |three _ _ _ _ _ l m r=>labels l++labels m++labels r end.
Definition entry ports j := arrows(map col ports)(col j).
Fixpoint clauses {q}(p:sheet q) (j:nat) := let k:=S j in
 match p with
 | zero _ _=>[entry [] j]
 | one _ _ _ l=>entry [k] j::clauses l k
 | two _ _ _ _ l r=>let t:=k+length(labels l) in entry [k;t] j::clauses l k++clauses r t
 | three _ _ _ _ _ l m r=>let t:=k+length(labels l) in let s:=t+length(labels m) in
   entry [k;t;s] j::clauses l k++clauses m t++clauses r s end.
Definition eq_expr (x y:expr):{x=y}+{x<>y}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition position a (xs:list expr) : In a xs->{i | i<length xs /\ nth i xs(col 0)=a}.
Proof.
 induction xs as [|y ys pick];intros yes;[contradiction|].
 destruct(eq_expr y a)as [eq|diff];[exists 0;simpl;auto with arith|].
 destruct(pick ltac:(destruct yes;tauto))as [i [bound same]];exists(S i);simpl;auto with arith.
Defined.
Definition member D a (inside:In a D) : proof D a.
Proof. destruct(position a D inside)as [i [fit <-]];exact(index D i fit). Defined.
Lemma head_clause {q}(p:sheet q) j D : incl(clauses p j)D -> proof D(col j).
Proof.
 revert j;induction p;intros j use;cbn [clauses] in use.
 - apply member,use;left;reflexivity.
 - eapply elim;[exact(member D _ (use _ (or_introl eq_refl)))|apply IHp;intros b h;apply use;right;exact h].
 - eapply elim;[eapply elim;[exact(member D _ (use _ (or_introl eq_refl)))|apply IHp1;intros b0 h;apply use;right;apply in_or_app;auto]|].
   apply IHp2;intros b0 h;apply use;right;apply in_or_app;auto.
 - eapply elim;[eapply elim;[eapply elim;[exact(member D _ (use _ (or_introl eq_refl)))|apply IHp1;intros z h;apply use;right;apply in_or_app;auto]|]|].
   + apply IHp2;intros z h;apply use;right;apply in_or_app;right;apply in_or_app;auto.
   + apply IHp3;intros z h;apply use;right;apply in_or_app;right;apply in_or_app;auto.
Defined.
Definition contract {q}(p:sheet q) := fold_left(fun x y=>arr y x)(clauses p 0)(col 0).
Definition ar {q}(p:sheet q) := length(labels p).
Definition classifier {q}(p:sheet q) := signature (ar p)(contract p).
Definition inhabitant {q}(p:sheet q) := observation (ar p)(contract p)
 (discharge _ _ (head_clause p 0 _ (fun _ x=>x))).
Print Assumptions inhabitant.

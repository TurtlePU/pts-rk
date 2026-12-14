From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia Logic.ConstructiveEpsilon.
From DirectWindow Require Import Window Ladder.
Import E ListNotations.
Definition height (qs:list query) := fold_right Nat.max 0 (map (fun q=>depth(fst q)) qs).
Lemma tall qs q : In q qs -> depth(fst q)<=height qs.
Proof. induction qs as [|a rest ih];intros h;[inversion h|].
 change (depth(fst q)<=Nat.max(depth(fst a))(height rest)).
 destruct h as [<-|i];[lia|specialize(ih i);lia]. Qed.
Definition descendants qs r := flat_map(fun q=>children(fst q)(snd q)r)qs.
Lemma descend L qs r : exact_list L (descendants qs r) -> forall q, In q qs ->
 exact_list L(children(fst q)(snd q)r).
Proof. intros h q i z j;apply h;apply in_flat_map;exists q;auto. Qed.
Lemma include_left L (qs other:list query) : exact_list L(qs++other) -> exact_list L qs.
Proof. intros h q i;apply h,in_or_app;auto. Qed.
Lemma include_right L (qs other:list query) : exact_list L(qs++other) -> exact_list L other.
Proof. intros h q i;apply h,in_or_app;auto. Qed.
(** Add observations at the two bound variables of the published query. *)
Theorem at_three (em:forall P:Prop,P \/ ~P) floor (a b c:list query) :
 exists r s l, floor<=r /\ floor<=s /\ exact_list(r::s::l)a /\ exact_list(s::l)b /\ exact_list l c.
Proof.
 destruct(thresholds em a)as [p step];pose(r:=Nat.max p floor).
 pose(mid:=b++descendants a r);destruct(thresholds em mid)as [q next];pose(s:=Nat.max q floor).
 pose(last:=c++descendants mid s).
 destruct(finite_cover em (height last) last s (tall last))as [l [_ [_ ok]]].
 assert(middle:exact_list(s::l)mid).
 { intros [f v] i;apply(next s ltac:(unfold s;lia) _ i l);
   apply(descend _ _ _ (include_right _ _ _ ok) _ i). }
 exists r,s,l;repeat apply conj;try (unfold r,s;lia).
 - intros [f v] i;apply(step r ltac:(unfold r;lia) _ i (s::l)).
   apply(descend _ _ _ (include_right _ _ _ middle) _ i).
 - exact(include_left _ _ _ middle).
 - exact(include_left _ _ _ ok).
Qed.
(** Enumerate all range vectors with length and entries at most the fuel. *)
Fixpoint vectors (width len:nat) : list(list nat) := match len with
 | 0 => [[]] | S k=> []::flat_map(fun x=>map(cons x)(vectors width k))(seq 0 (S width)) end.
Lemma listed l width : (forall i,In i l->i<=width) -> forall len,length l<=len -> In l(vectors width len).
Proof.
 induction l as [|x l ih];intros paid [|len] fits;simpl in *;auto;try lia.
 right;change (In (x::l)(flat_map(fun y=>map(cons y)(vectors width len))(seq 0 (S width))));apply in_flat_map;exists x;split;[apply in_seq;split;[lia|specialize(paid x (or_introl eq_refl));lia]|].
 apply in_map;apply ih;auto with arith.
Qed.
Definition found (test:list nat->bool) fuel := find test(vectors fuel fuel).
Definition choose (test:list nat->bool) (possible:exists l,test l=true) : {l | test l=true}.
Proof.
 assert(has:exists fuel,match found test fuel with Some _=>True|None=>False end).
 { destruct possible as [l ok];exists(Nat.max (length l)(fold_right Nat.max 0 l)).
   assert(incl: In l(vectors (Nat.max(length l)(fold_right Nat.max 0 l))
                      (Nat.max(length l)(fold_right Nat.max 0 l)))).
   { apply listed;[|lia]. intros i h;enough(i<=fold_right Nat.max 0 l)by lia.
     clear ok;induction l as [|x l ih];simpl in *;[tauto|destruct h;subst;auto with arith;specialize(ih H);lia]. }
   unfold found;destruct(find _ _)eqn:e;auto;pose proof(find_none _ _ e l incl);congruence. }
 destruct(constructive_indefinite_ground_description_nat _ (fun n=>
   match found test n as o return {match o with Some _=>True|None=>False end}+{~match o with Some _=>True|None=>False end}
   with Some _=>left I|None=>right (fun f=>f) end) has)as [n ok].
 unfold found in ok;destruct(find test(vectors n n))as [l|]eqn:e;[exists l;exact(proj2(find_some _ _ e))|contradiction].
Defined.
Print Assumptions at_three.
Print Assumptions choose.

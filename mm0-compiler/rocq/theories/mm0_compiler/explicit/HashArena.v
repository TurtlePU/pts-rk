From Stdlib Require Import List PeanoNat Bool Compare_dec Wf_nat Lia.
Import ListNotations.

(** JavaScript keeps variable and nullary-operator slots in separate arrays.
    A nonempty application's key is the head followed by numerical child IDs.
    These three disjoint cases present one partial bijection. *)
Inductive key:=variable (slot:nat)|app (head:nat) (args:list nat).
Definition key_dec (x y:key):{x=y}+{x<>y}.
Proof. decide equality;apply list_eq_dec || idtac;apply Nat.eq_dec. Defined.
Definition put {A X} (eqd:forall x y:A,{x=y}+{x<>y}) (f:A->X) i x j:=
 if eqd j i then x else f j.
Record table:=Table { next:nat; lookup:key->option nat; node:nat->option key }.
Definition empty:=Table 0 (fun _=>None) (fun _=>None).
Definition children k:=match k with variable _=>[]|app _ xs=>xs end.
Definition invariant t:=(forall k i,lookup t k=Some i <-> node t i=Some k) /\
 (forall i k,node t i=Some k -> i<next t /\ Forall (fun j=>j<i) (children k)).
Lemma empty_valid : invariant empty.
Proof. unfold invariant;split;intros;cbn in *;intuition discriminate. Qed.
Definition intern t k :=match lookup t k with Some i=>(t,i)|None=>
 (Table (S(next t)) (put key_dec (lookup t) k (Some(next t)))
                    (put Nat.eq_dec (node t) (next t) (Some k)),next t) end.
Theorem inserted t k : invariant t->Forall (fun i=>i<next t) (children k)->
 let '(u,i):=intern t k in invariant u /\ lookup u k=Some i /\
 (forall v j,lookup t v=Some j->lookup u v=Some j).
Proof. intros [Inv Old] K;unfold intern;destruct (lookup t k) as [i|] eqn:E.
 - split;[now split|split;[exact E|auto]].
 - assert (N:node t (next t)=None).
   { destruct (node t (next t)) as [v|] eqn:V;auto;destruct (Old _ _ V);lia. }
   cbn zeta;split.
   + split;cbn [next lookup node];unfold put.
     * intros v j;destruct (key_dec v k) as [->|D],(Nat.eq_dec j (next t)) as [->|F];try rewrite E,N;
       try solve [split;congruence|apply Inv].
       -- split;[congruence|intros J;apply Inv in J;congruence].
       -- split;[intros V;apply Inv in V;congruence|congruence].
     * intros j v;destruct (Nat.eq_dec j (next t)) as [->|F];intro V.
       -- inversion V;subst;split;[lia|exact K].
       -- destruct (Old _ _ V);split;[lia|assumption].
   + unfold put;cbn [lookup];split;[unfold put;destruct (key_dec k k);congruence|].
     intros v j O;unfold put;destruct (key_dec v k);congruence. Qed.
Theorem identity t k i j : invariant t -> lookup t k=Some i -> node t j=Some k -> i=j.
Proof. intros [B _] I J;apply B in J;congruence. Qed.

(** A total finite fold over node numbers, with arbitrary denotations for
    variables and ranked constructors. Unallocated IDs keep the default. *)
Section Algebra.
Context {X:Type} (fallback:X) (var:nat->X) (apply_:nat->list X->X).
Definition action (v:nat->X) k:=match k with variable i=>var i|app h xs=>apply_ h (map v xs) end.
Fixpoint values t n : nat->X:=match n with 0=>fun _=>fallback|S j=>
 let previous:=values t j in match node t j with
 |None=>previous|Some k=>put Nat.eq_dec previous j (action previous k) end end.
Lemma older t n m i : i<n->n<=m->values t m i=values t n i.
Proof. intros I N;induction N;[reflexivity|cbn [values];destruct (node t m);auto].
 unfold put;destruct (Nat.eq_dec i m);[lia|assumption]. Qed.
Definition denote t:=values t (next t).
Lemma local_action v w k : (forall i,In i (children k)->v i=w i)->action v k=action w k.
Proof. destruct k;cbn;auto;intros E;f_equal;apply map_ext_in,E. Qed.
Theorem denotes t i k : invariant t->node t i=Some k->denote t i=action (denote t) k.
Proof. intros [_ H] E;destruct (H _ _ E) as [I C];unfold denote;rewrite (older t (S i) _ i) by lia.
 cbn [values];rewrite E;unfold put at 1;destruct (Nat.eq_dec i i);[|congruence].
 apply local_action;intros j J;symmetry;apply older;[eapply (proj1 (Forall_forall _ _) C);eassumption|lia]. Qed.
End Algebra.

(** The theorem-call loop follows the callee's postorder, substituting
    actual IDs into constructor keys before looking them up in the caller.
    Compare the forward loop with an arbitrary successful MM0 unification. *)
Definition bank:=nat->option nat.
Fixpoint collect (m:bank) ids:=match ids with []=>Some []|i::rest=>match m i,collect m rest with
 | Some x,Some xs=>Some (x::xs)|_,_=>None end end.
Lemma collection m ids xs : collect m ids=Some xs <->
 Forall2 (fun i j=>m i=Some j) ids xs.
Proof. revert xs;induction ids as [|i rest IH];intros xs;cbn [collect].
 - split;[intros [= <-];constructor|inversion 1;reflexivity].
 - split.
   + destruct (m i) eqn:M,(collect m rest) eqn:C;try discriminate;intros [= <-];constructor;auto;now apply IH.
   + intros F;inversion F;subst;rewrite H1,(proj2 (IH _) H3);reflexivity. Qed.
Definition image t args m k:=match k with variable i=>args i | app h ids=>match collect m ids with
 |Some xs=>lookup t (app h xs)|None=>None end end.
Definition present:=nat->bool.
Definition replay from into (scope:present) args ids m:=
 fold_left (fun state i=>match state,node from i with Some u,Some k=>
 match image into args u k with Some e=>if scope e then Some (put Nat.eq_dec u i (Some e)) else None|None=>None end
 |_,_=>None end) ids (Some m).
Definition mapped from into args (m:bank) i e:=exists k,node from i=Some k /\ match k with
 | variable a=>args a=Some e|app h xs=>exists ys,node into e=Some(app h ys) /\
 Forall2 (fun x y=>m x=Some y) xs ys end.
Definition extends (m n:bank):=forall i e,m i=Some e->n i=Some e.
Lemma collect_ext m n xs ys : extends m n ->collect m xs=Some ys->collect n xs=Some ys.
Proof. intros X H;apply collection in H;apply collection;induction H;constructor;auto. Qed.
Lemma lookup_image into args s k best e : invariant into->extends s best ->
 image into args s k=Some e -> match k with variable a=>args a=Some e|app h xs=>
 exists ys,node into e=Some(app h ys) /\ Forall2 (fun x y=>best x=Some y) xs ys end.
Proof. intros [B _] X;destruct k;cbn [image];auto;destruct (collect s args0) eqn:C;try discriminate.
 intro E;exists l;split;[now apply B|apply collection;(eapply collect_ext;eassumption)]. Qed.
Print Assumptions inserted.
Print Assumptions denotes.

Lemma mapped_ext from into args m n i e : extends m n ->mapped from into args m i e->mapped from into args n i e.
Proof. intros E [k [K H]];exists k;split;auto;destruct k;cbn in *;auto.
 destruct H as [ys [Y P]];exists ys;split;auto.
 apply collection;(eapply collect_ext;[exact E|now apply collection]). Qed.
Lemma installed_at (m:bank) i v : put Nat.eq_dec m i v i=v.
Proof. unfold put;destruct Nat.eq_dec;congruence. Qed.
Lemma put_before (m:bank) i e : m i=None->extends m (put Nat.eq_dec m i (Some e)).
Proof. unfold put,extends;intros N j v V;destruct (Nat.eq_dec j i);congruence. Qed.
Theorem replay_sound from into scope args ids : forall m out,
 invariant into->NoDup ids -> (forall i,In i ids->m i=None) ->
 replay from into scope args ids m=Some out -> extends m out /\
 forall i,In i ids->exists e,out i=Some e /\ scope e=true /\ mapped from into args out i e.
Proof. induction ids as [|i ids IH];intros m out V N Free;[cbn;intros [= <-];split;[unfold extends;auto|intros j []]|].
 assert (abort:forall rest,fold_left (fun state j=>match state,node from j with Some u,Some v=>
 match image into args u v with Some e=>if scope e then Some (put Nat.eq_dec u j (Some e)) else None
 |None=>None end|_,_=>None end) rest None=None).
 { induction rest;cbn;auto. }
 inversion N as [|? ? Fresh Each];subst;unfold replay;cbn [fold_left].
 destruct (node from i) as [k|] eqn:K;[|rewrite abort;discriminate].
 destruct (image into args m k) as [e|] eqn:E;[|rewrite abort;discriminate].
 destruct (scope e) eqn:S;[|rewrite abort;discriminate].
 set (t:=put Nat.eq_dec m i (Some e)).
 assert (A:extends m t) by (apply put_before,Free;now left).
 assert (B:forall j,In j ids->t j=None).
 { unfold t,put;intros j J;destruct (Nat.eq_dec j i);[subst;contradiction|apply Free;now right]. }
 intro H;destruct (IH t out V Each B H) as [P Q].
 assert (MO:extends m out) by (intros j x J;apply P,A,J).
 split;auto;intros j [<-|J];[|apply Q,J];exists e;split;[apply P,installed_at|split;auto].
 exists k;split;[exact K|eapply lookup_image;eassumption]. Qed.

Inductive ordered (from:table) (available:nat->Prop) :list nat->Prop:=
| done : ordered from available []
| following i k rest: node from i=Some k->Forall available (children k)->
 ordered from (fun j=>j=i \/ available j) rest->ordered from available (i::rest).
Definition agrees_on have (m n:bank):=forall i,have i->m i=n i.
Lemma collect_agrees have m best xs ys : Forall have xs -> agrees_on have m best ->
 Forall2 (fun i j=>best i=Some j) xs ys -> collect m xs=Some ys.
Proof. intros A B M;apply collection;induction M;[constructor|];inversion A;subst;constructor;auto;now rewrite B. Qed.
Theorem replay_complete from into scope args best ids have :
 invariant into->ordered from have ids ->
 (forall i,In i ids->exists e,best i=Some e /\ scope e=true /\ mapped from into args best i e) ->
 forall m,agrees_on have m best->exists out,replay from into scope args ids m=Some out /\
 agrees_on (fun i=>In i ids \/ have i) out best.
Proof. intros [Inv Bounds] Ord;induction Ord as [have|have i k rest N Children Ord IH];intros Sol m A.
 - exists m;split;[reflexivity|intros j [[]|H];now apply A].
 - destruct (Sol i (or_introl eq_refl)) as [e [M [P [v [V H]]]]];rewrite N in V;inversion V;subst v.
   assert (E:image into args m k=Some e).
   { destruct k as [a|h xs];cbn [image];auto. destruct H as [ys [Y T]];cbn [children] in Children.
     rewrite (collect_agrees _ _ _ _ _ Children A T);now apply Inv. }
   set (t:=put Nat.eq_dec m i (Some e)).
   assert (A':agrees_on (fun j=>j=i \/ have j) t best).
   { unfold agrees_on,t,put;intros j [->|J];destruct Nat.eq_dec;congruence || now apply A. }
   destruct (IH (fun j I=>Sol j (or_intror I)) t A') as [out [O Q]].
   exists out;split;[unfold replay;cbn [fold_left];now rewrite N,E,P|].
   intros j [[Eq|I]|J];apply Q;intuition congruence. Qed.
Print Assumptions replay_sound.
Print Assumptions replay_complete.

Lemma outside from into (scope:nat->bool) args ids i : forall st out,
 ~In i ids -> fold_left (fun state j=>match state,node from j with Some u,Some v=>
 match image into args u v with Some e=>if scope e then Some (put Nat.eq_dec u j (Some e)) else None
 |None=>None end|_,_=>None end) ids st=Some out->option_map (fun t:bank=>t i) st=Some(out i).
Proof. induction ids as [|j rest IH];intros st out N;cbn [fold_left];[intros [= ->];reflexivity|].
 assert (F:i<>j /\ ~In i rest) by (cbn in N;intuition congruence).
 intro E;apply IH in E;[|tauto]. destruct st as [u|];cbn in *;try discriminate.
 destruct (node from j) as [k|];try discriminate;destruct (image into args u k) as [v|];try discriminate.
 destruct (scope v);try discriminate;cbn in E;unfold put in E;destruct (Nat.eq_dec i j);intuition congruence. Qed.

Theorem call_denotation {X} (d:X) (leaf:nat->X) (cons_:nat->list X->X)
 from into scope args ids out :
 invariant from->invariant into->NoDup ids ->
 replay from into scope args ids (fun _=>None)=Some out ->
 let target:=denote d leaf cons_ into in
 let source:=denote d (fun i=>match args i with Some e=>target e|None=>d end) cons_ from in
 forall i e,out i=Some e->source i=target e.
Proof. intros F T D R target source.
 destruct (replay_sound _ _ _ _ _ _ _ T D (fun _ _=>eq_refl) R) as [_ M].
 assert (all:forall i e,out i=Some e->mapped from into args out i e).
 { intros i e A;destruct (in_dec Nat.eq_dec i ids) as [I|I].
   - destruct (M i I) as [v [V [_ H]]];congruence.
   - unfold replay in R;pose proof (outside _ _ _ _ _ _ _ _ I R) as O;cbn in O;congruence. }
 intro i;induction i as [i IH] using lt_wf_ind;intros e A.
 destruct (all _ _ A) as [k [K H]]. unfold source;rewrite (denotes _ _ _ _ _ _ F K).
 destruct k as [j|h xs];cbn [action] in *;[now rewrite H|].
 destruct H as [ys [Y J]];unfold target at 2;rewrite (denotes _ _ _ _ _ _ T Y);cbn [action].
 f_equal;pose proof (proj2 (proj2 F _ _ K)) as Before;cbn [children] in Before.
 fold source target;clear -J Before IH;induction J;[reflexivity|].
 inversion Before;subst;cbn;f_equal;auto. Qed.
Print Assumptions call_denotation.

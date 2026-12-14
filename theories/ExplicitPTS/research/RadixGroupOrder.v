From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget.
From PTSrk.ExplicitPTS.research Require Import OccurrenceViews RadixCatalog.
Import ListNotations.
Set Implicit Arguments.

(** Scanning preorder backwards gives a group its final position as soon
    as the group's first item is encountered. The directory uses exactly
    that order. Within each group, the source addresses remain increasing. *)
Definition keys(gs:groups):=map (@fst tree (list nat)) gs.
Lemma insert_order x p gs:keys(insert_hit x p gs)=
 if in_dec tree_eq x(keys gs) then keys gs else keys gs++[x].
Proof. induction gs as [|[y ps] gs IH];[reflexivity|];cbn [insert_hit].
 destruct(tree_eq x y)as[->|N].
 - change (y::keys gs=if in_dec tree_eq y(y::keys gs) then y::keys gs else (y::keys gs)++[y]).
   destruct(in_dec tree_eq y(y::keys gs));[reflexivity|exfalso;apply n;now left].
 - change (y::keys(insert_hit x p gs)=if in_dec tree_eq x(y::keys gs) then y::keys gs else (y::keys gs)++[x]).
   rewrite IH;destruct(in_dec tree_eq x(y::keys gs))as [I|D];destruct(in_dec tree_eq x(keys gs))as [K|L];try reflexivity;
   exfalso;try (cbn in I); try (cbn in D);intuition congruence.
Qed.
Theorem directory_order rows:keys(group_roots rows)=rev(nodup tree_eq(map (@fst tree nat) rows)).
Proof. induction rows as [|[x p] rows IH];[reflexivity|].
 cbn [group_roots map fst nodup];rewrite insert_order,IH.
 destruct(in_dec tree_eq x(map (@fst tree nat)rows))as[I|N];
 destruct(in_dec tree_eq x(rev(nodup tree_eq(map (@fst tree nat)rows))))as[J|K];
 try reflexivity;exfalso.
 - apply K;rewrite <-in_rev,nodup_In;exact I.
 - apply N;rewrite <-in_rev,nodup_In in J;exact J.
Qed.
Lemma occurrences_preorder t:forall start,map (@snd tree nat)(roots t start)=seq start(size t).
Proof. induction t;intro start;try reflexivity.
 cbn [roots size seq map snd];rewrite map_app,IHt1,IHt2;f_equal;rewrite seq_app;reflexivity.
Qed.
Definition addresses(x:tree)(rows:list(tree*nat)):=
 map (@snd tree nat)(filter(fun e=>if tree_eq x(fst e) then true else false)rows).
Lemma lookup_hits x rows:hits x(group_roots rows)=addresses x rows.
Proof. induction rows as [|[y p] rows IH];[reflexivity|].
 cbn [group_roots];rewrite inserted_hits,IH;unfold addresses;cbn [filter fst map];destruct(tree_eq x y);reflexivity.
Qed.
Lemma keys_unique rows:NoDup(keys(group_roots rows)).
Proof. rewrite directory_order;apply NoDup_rev,NoDup_nodup. Qed.
Lemma member_hits gs x ps:NoDup(keys gs)->In(x,ps)gs->hits x gs=ps.
Proof. induction gs as [|[y ns] gs IH];intros K I;[contradiction|].
 change(NoDup(y::keys gs))in K;apply NoDup_cons_iff in K as [N All];destruct I as [E|I];cbn [hits].
 - injection E as <- <-;destruct(tree_eq y y);congruence.
 - destruct(tree_eq x y)as[<-|D];[exfalso;apply N;exact(in_map (@fst tree (list nat)) _ _ I)|now apply IH].
Qed.
Definition group_by_last rows:=map(fun x=>(x,addresses x rows))(rev(nodup tree_eq(map (@fst tree nat) rows))).
Theorem exact_groups rows:group_by_last rows=group_roots rows.
Proof. unfold group_by_last;rewrite <-directory_order;unfold keys;rewrite map_map.
 rewrite <-(map_id (group_roots rows))at 2;apply map_ext_in;intros[x ps] I;cbn;f_equal.
 rewrite <-lookup_hits;eapply member_hits;[apply keys_unique|exact I].
Qed.
(** Reverse processing can emit the gap *after* a hit before the marker.
    The two cells are prepended together. This handles touching occurrences
    and the terminal zero-length gap without a special case. *)
Fixpoint backward(pin w start cursor:nat)(rs:list nat)(tail:list(nat*nat)):=match rs with
 |[] => (start,cursor-start)::tail
 |p::rest=>backward pin w start p rest ((pin,1)::(p+w,cursor-(p+w))::tail)end.
Lemma close_run pin w start p:forall back c acc,backward pin w start c(back++[p])acc=
 (start,p-start)::(pin,1)::backward pin w(p+w)c back acc.
Proof. induction back;intros;cbn;auto. Qed.
Theorem backward_exact pin w start xs:forall limit tail,
 backward pin w start limit(rev xs)tail=pieces pin w start limit xs++tail.
Proof. revert start;induction xs as [|p xs IH];intros start limit tail;[reflexivity|].
 cbn [rev pieces];rewrite close_run,IH;reflexivity.
Qed.
Print Assumptions exact_groups.
Print Assumptions backward_exact.

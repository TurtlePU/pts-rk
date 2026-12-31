From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixRankBits.
Import ListNotations.
Set Implicit Arguments.

(** The payload follows the copy of the key on the same bit string.
    On a boundary shared by two equal keys the change flag remains false. *)
Definition row := (bool * list bool)%type.
Inductive marked := tip (change current:bool) (remaining:list bool)
 | fork (next:bool) (l r:marked).
Fixpoint up (t:rope row) : bool*marked :=
 match t with
 | Leaf(d,bs)=>let b:=hd false bs in (b,tip d b (tl bs))
 | Fork l r=>let '(b,u):=up l in let '(c,v):=up r in (b,fork c u v)
 end.
Definition difference b (after:option bool) := match after with None=>false | Some c=>xorb b c end.
Fixpoint down (next:option bool) t : rope row :=
 match t with
 | tip d b bs=>Leaf(d || difference b next,bs)
 | fork c l r=>Fork(down (Some c) l)(down next r)
 end.
Definition pass t := down None (snd(up t)).
Definition first_digit (x:row) := hd false (snd x).
Fixpoint update (xs:list row) (after:option bool) : list row :=
 match xs with []=>[] | (d,bs)::rest=>
   let next:=match rest with []=>after|q::_=>Some(first_digit q) end in
   (d || difference (hd false bs) next,tl bs)::update rest after end.

Lemma first_up t : Some(fst(up t))=option_map first_digit (hd_error(seq_of t)).
Proof.
 induction t as [[d bs]|l L r R];[reflexivity|]. cbn [up seq_of].
 destruct (up l),(up r);cbn [fst] in *;rewrite L.
 destruct (seq_of l) eqn:E;[exfalso|reflexivity].
 pose proof (@seq_length _ l) as H;rewrite E in H;cbn in H.
 assert (0<RadixPartition.leaves l) by (clear E L H;induction l;cbn;lia);lia.
Qed.
Lemma update_app xs ys p : forall y,hd_error ys=Some y ->
 update (xs++ys) p=update xs (Some(first_digit y))++update ys p.
Proof. induction xs as [|[d bs] xs IH];intros y E;[reflexivity|].
 cbn [List.app update]. rewrite (IH y E);destruct xs as [|[e cs] xs];[destruct ys;inversion E;reflexivity|reflexivity].
Qed.
Lemma pass_contents t p : seq_of(down p (snd(up t)))=update (seq_of t) p.
Proof.
 revert p;induction t as [[d bs]|l L r R];intro p;[reflexivity|].
 cbn [up seq_of];destruct (up l) as [a u],(up r) as [b v] eqn:V;cbn [snd down seq_of] in *.
 rewrite L,R. pose proof(first_up r) as F;rewrite V in F;cbn [fst] in F.
 destruct (hd_error(seq_of r)) as [y|] eqn:Y;[|discriminate].
 cbn [option_map] in F;injection F as ->;symmetry;now apply update_app.
Qed.
Fixpoint scan_pairs (xs:list row)(after:option (list bool)) : list (row*option(list bool)) :=
 match xs with []=>[] | x::rest=>(x,match rest with []=>after|q::_=>Some(snd q) end)::scan_pairs rest after end.
Definition dropnext := option_map (@tl bool).
Definition bitnext := option_map (hd false).
Definition consume (z:row*option(list bool)) : row*option(list bool) :=
 let '((d,bs),n):=z in ((d || difference (hd false bs)(bitnext n),tl bs),dropnext n).
Lemma paired_update xs tail : scan_pairs (update xs (bitnext tail)) (dropnext tail) =
 map consume (scan_pairs xs tail).
Proof.
 induction xs as [|[d bs] xs IH];[reflexivity|].
 cbn [update scan_pairs map];rewrite <-IH. destruct xs as [|[e cs] xs];reflexivity.
Qed.
Lemma pairs_rows xs tail : map fst (scan_pairs xs tail)=xs.
Proof. induction xs as [|[d bs] xs IH];cbn [scan_pairs map fst];congruence. Qed.
Definition mark w (xs:list row) := Nat.iter w (fun ys=>update ys None) xs.
Lemma after_passes t w : seq_of(Nat.iter w pass t)=mark w (seq_of t).
Proof. induction w;[reflexivity|];change (seq_of(down None (snd(up(Nat.iter w pass t))))=update (mark w (seq_of t)) None);rewrite pass_contents,IHw;reflexivity. Qed.
Lemma marks_by_row xs w : scan_pairs (mark w xs) None =
 map (Nat.iter w consume) (scan_pairs xs None).
Proof.
 induction w as [|w IH];[symmetry;apply map_id|].
 change (scan_pairs(update (mark w xs) (bitnext None)) (dropnext None)=map (Nat.iter (S w) consume) (scan_pairs xs None)).
 rewrite paired_update,IH,map_map;reflexivity.
Qed.
Fixpoint agrees (w:nat) (a b:list bool) :=
 match w with 0=>true|S j=>Bool.eqb (hd false a)(hd false b) && agrees j (tl a)(tl b) end.
Definition mismatch w a b := match b with None=>false|Some bs=>negb(agrees w a bs) end.
Lemma consume_value w : forall d bs n,
 fst(Nat.iter w consume ((d,bs),n))=(d || mismatch w bs n,skipn w bs).
Proof.
 induction w as [|w IH];intros d bs n.
 - destruct n,d;reflexivity.
 - rewrite Nat.iter_succ_r;cbn [consume]. rewrite IH.
   replace (skipn (S w) bs) with (skipn w (tl bs)) by (destruct bs;cbn;now rewrite ?skipn_nil).
   destruct n as [cs|];cbn [mismatch bitnext dropnext option_map agrees difference];
   [destruct d,(hd false bs),(hd false cs),(agrees w (tl bs) (tl cs))|destruct d];reflexivity.
Qed.
Theorem marked_rows w t : seq_of(Nat.iter w pass t)=
 map (fun '((d,bs),n)=>(d || mismatch w bs n,skipn w bs)) (scan_pairs (seq_of t) None).
Proof.
 rewrite after_passes,<-(pairs_rows (mark w (seq_of t)) None),marks_by_row,map_map.
 apply map_ext;intros [[d bs] n];apply consume_value.
Qed.

Lemma agrees_keys w : forall k l x y, length k=w -> length l=w ->
 (agrees w (k++x) (l++y)=true <-> k=l).
Proof.
 induction w as [|w IH];intros [|b k] [|c l] x y K L;try discriminate;[tauto|].
 cbn [length] in K,L;cbn [agrees List.app hd tl]. rewrite andb_true_iff, Bool.eqb_true_iff,IH by lia.
 split;[intros [-> ->];reflexivity|intros E;injection E;auto].
Qed.
Lemma step_shape t : RadixPartition.leaves(pass t)=RadixPartition.leaves t /\
 RadixPartition.height(pass t)=RadixPartition.height t.
Proof.
 assert (G:forall t p, RadixPartition.leaves(down p (snd(up t)))=RadixPartition.leaves t /\
 RadixPartition.height(down p (snd(up t)))=RadixPartition.height t).
 { intros t0;induction t0 as [[d bs]|l L r R];intro p;[split;reflexivity|].
   cbn [up];destruct (up l) as [a u],(up r) as [b v];cbn [down snd RadixPartition.leaves RadixPartition.height] in *.
   destruct (L (Some b)) as [X Y],(R p) as [Z W];now rewrite X,Y,Z,W. }
 apply G.
Qed.
Print Assumptions marked_rows.

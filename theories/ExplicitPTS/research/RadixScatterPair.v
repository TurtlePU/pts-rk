From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScatter.
Import ListNotations.
Set Implicit Arguments.

(** Filtering a finished home sort can be pushed into the input tree.
    This captures the physical fork shape as well as the ordered rows. *)
Fixpoint prune {A B} (f:A->option B) (t:rope A) : option(rope B) :=
 match t with Leaf a=>option_map Leaf (f a)
 | Fork l r=>append (prune f l)(prune f r) end.
Definition keep {A B} (f:A->option B)(t:option(rope A)) :=
 match t with None=>None | Some u=>prune f u end.
Definition maybe {A B} (f:A->option B) (x:option A) :=match x with None=>None | Some a=>f a end.
Lemma keep_append {A B} (f:A->option B) l r : keep f (append l r)=append (keep f l)(keep f r).
Proof. destruct l as [l|],r as [r|];try reflexivity;cbn [keep append];destruct (prune f l);reflexivity. Qed.
Lemma keep_twice {A B C} (f:B->option C)(g:A->option B) t :
 keep f (keep g t)=keep (fun a=>maybe f (g a)) t.
Proof. destruct t as [t|];[|reflexivity]. induction t as [a|l L r R].
 - cbn [keep prune];destruct(g a);reflexivity.
 - cbn [keep prune] in *;rewrite keep_append,L,R;reflexivity.
Qed.
Lemma keep_ext {A B} (f g:A->option B) t : (forall x,f x=g x) -> keep f t=keep g t.
Proof. intro H;destruct t as [t|];[|reflexivity]. induction t as [a|l L r R];cbn [keep prune] in *;now rewrite ?H,?L,?R. Qed.
Lemma keep_all {A} (t:option(rope A)) : keep (@Some A) t=t.
Proof. destruct t as [t|];[|reflexivity]. induction t as [a|l L r R];cbn [keep prune] in *;now rewrite ?L,?R. Qed.
Definition choose {A B} (bit:A->bool*B)(side:bool) (x:A) :=
 let '(d,y):=bit x in if Bool.eqb d side then Some y else None.
Lemma separate {A B} (bit:A->bool*B) t :
 split_map bit t=(prune (choose bit false) t,prune (choose bit true) t).
Proof. induction t as [a|l L r R];cbn [split_map prune].
 - unfold choose;destruct(bit a) as [[] b];reflexivity.
 - now rewrite L,R.
Qed.
Lemma pass {A B} (bit:A->bool*B) t :
 pass_map bit t=append (keep (choose bit false) t) (keep (choose bit true) t).
Proof. destruct t as [t|];[cbn [pass_map];now rewrite separate|reflexivity]. Qed.

Fixpoint match_key {A} (pattern:list bool) (x:cursor A) : option(cursor A) :=
 match pattern with []=>Some x | b::tl=>maybe (match_key tl) (choose pop_bit b x) end.
Lemma match_snoc {A} p b (x:cursor A) :
 match_key (p++[b]) x=maybe (choose pop_bit b)(match_key p x).
Proof. revert x;induction p as [|d p IH];intros x;cbn [List.app match_key].
 - cbn [maybe];destruct(choose pop_bit b x);reflexivity.
 - destruct(choose pop_bit d x) as [y|];[apply IH|reflexivity].
Qed.
Definition banks:=option(rope(cursor bytes)).
Fixpoint trie {A} (h:nat) (at_key:list bool->option(rope A)) (high:list bool) : option(rope A) :=
 match h with 0=>at_key high | S j=>append(trie j at_key(false::high))(trie j at_key(true::high)) end.
Lemma trie_keep {A B} h (f:A->option B) ks p :
 keep f (trie h ks p)=trie h (fun k=>keep f (ks k)) p.
Proof. revert p;induction h;intro;[reflexivity|cbn [trie];now rewrite keep_append,!IHh]. Qed.
Lemma trie_snoc {A} n (ks:list bool->option(rope A)) last :
 forall p,trie n (fun k=>ks(k++last)) p=trie n ks (p++last).
Proof. induction n;intro;[reflexivity|cbn [trie];now rewrite !IHn]. Qed.
Lemma trie_ext {A} n (f g:list bool->option(rope A)) high :
 (forall k,length k=n+length high -> f k=g k) -> trie n f high=trie n g high.
Proof. revert high;induction n;intros high H;[apply H;lia|].
 cbn [trie];f_equal;apply IHn;intros k K;apply H;cbn [length] in K;lia.
Qed.
Lemma sorted_shape h (t:banks) :
 returned h t=trie h (fun k=>keep (match_key k) t) [].
Proof.
 induction h;[symmetry;apply keep_all|].
 change (pass_map (@pop_bit bytes) (returned h t)=trie (S h) (fun k=>keep(match_key k)t) []).
 rewrite IHh,pass,!trie_keep;cbn [trie];apply f_equal2.

 all:match goal with |- _=trie _ _ [?b] => pose proof (trie_snoc h (fun k=>keep(match_key k)t) [b] []) as N;cbn [List.app] in N;rewrite <-N end.
 all:apply trie_ext;intros k _;rewrite keep_twice;apply keep_ext.
 all:intro a;symmetry;apply match_snoc.
Qed.

Fixpoint pick_list {A B} (f:A->option B) xs:list B :=
 match xs with []=>[]|x::ys=>match f x with Some b=>b::pick_list f ys|None=>pick_list f ys end end.
Lemma pick_app {A B} (f:A->option B) xs ys : pick_list f (xs++ys)=pick_list f xs++pick_list f ys.
Proof. induction xs;cbn;[reflexivity|destruct(f a);cbn;congruence]. Qed.
Lemma keep_contents {A B} (f:A->option B) t : opt_contents(keep f t)=pick_list f (opt_contents t).
Proof. destruct t as [t|];[|reflexivity]. induction t as [a|l L r R];cbn [keep prune seq_of opt_contents] in *.
 - cbn [pick_list];destruct(f a);reflexivity.
 - now rewrite append_contents,pick_app,L,R.
Qed.
Lemma pick_perm {A B} (f:A->option B) xs ys : Permutation xs ys -> Permutation (pick_list f xs)(pick_list f ys).
Proof. induction 1;cbn;try constructor;try assumption.
 - destruct(f x);[constructor|];assumption.
 - destruct(f x),(f y);try apply perm_swap;reflexivity.
 - now transitivity (pick_list f l').
Qed.
Lemma nonempty {A} (t:rope A) : seq_of t<>[].
Proof. induction t;[discriminate|intro E;apply app_eq_nil in E;tauto]. Qed.
Lemma small_keep {A} (t:option(rope A)) (x:option A) :
 opt_contents t=match x with None=>[]|Some v=>[v] end -> t=option_map Leaf x.
Proof. destruct t as [[a|l r]|],x as [x|];cbn [opt_contents seq_of option_map];intros E;try congruence.
 - apply app_eq_unit in E as [[Z _]|[_ Z]];[now apply nonempty in Z|now apply nonempty in Z].
 - apply app_eq_nil in E as [Z _];now apply nonempty in Z.
Qed.
Definition eqbits:=list_eq_dec Bool.bool_dec.
Lemma full_match {A} k p (v:A):length k=length p ->
 match_key p (k,v)=if eqbits k p then Some([],v) else None.
Proof.
 revert k;induction p as [|b p IH];intros [|c k] W;cbn [length] in W;try discriminate;[reflexivity|].
 cbn [match_key choose pop_bit]. destruct c,b;cbn [Bool.eqb maybe];
 destruct(eqbits _ _) as [E|N];try congruence;
 rewrite IH by lia;destruct(eqbits k p);congruence.
Qed.
Definition entry:=(bytes*(bytes*bytes))%type.
Fixpoint duplex (xs:list entry):list(cursor bytes):=match xs with []=>[]
 |(k,(l,r))::tl=>(false::k,l)::(true::k,r)::duplex tl end.
Fixpoint find_pair k (xs:list entry):option(bytes*bytes) :=
 match xs with []=>None|(j,x)::tl=>if eqbits j k then Some x else find_pair k tl end.
Lemma find_absent k xs : ~In k (map fst xs) -> find_pair k xs=None.
Proof. induction xs as [|[p x] xs IH];[reflexivity|];cbn;intros N;destruct(eqbits p k);[tauto|apply IH;tauto]. Qed.
Definition member_side (b:bool)(p:bytes*bytes) : cursor bytes :=idle (if b then snd p else fst p).
Lemma select_duplex xs h k side : NoDup(map fst xs) ->
 Forall (fun p:entry=>length(fst p)=h) xs -> length k=h ->
 pick_list (match_key(side::k))(duplex xs)=
 match find_pair k xs with Some p=>[member_side side p]|None=>[] end.
Proof.
 induction xs as [|[j [l r]] xs IH];intros N W Len;[reflexivity|].
 inversion N as [|? ? Fresh U];inversion W as [|? ? Eq W'];cbn [fst] in *.
 cbn [duplex pick_list find_pair]. rewrite !full_match by (cbn;lia).
 rewrite IH by assumption. destruct side.
 all:destruct (eqbits j k)as [->|D];repeat match goal with
 | |- context[eqbits ?x ?y]=>destruct(eqbits x y)end;try congruence;rewrite ?find_absent by assumption;reflexivity.
Qed.
Lemma source_range h (xs:list entry) t : NoDup(map fst xs) ->
 Forall(fun e:entry=>length(fst e)=h) xs ->
 Permutation (opt_contents t) (duplex xs) ->
 forall side k,length k=h ->
 keep(match_key(side::k))t=option_map (fun v=>Leaf(member_side side v)) (find_pair k xs).
Proof.
 intros U W P side k K. pose proof (pick_perm (match_key(side::k)) P) as H.
 rewrite <-keep_contents, (@select_duplex xs h k side U W K) in H.
 destruct(find_pair k xs)as [p|].
 - apply (small_keep _ (Some(member_side side p))),Permutation_length_1_inv,Permutation_sym,H.
 - apply (small_keep _ None),Permutation_nil,Permutation_sym,H.
Qed.
Fixpoint expand (t:rope(bytes*bytes)) : rope(cursor bytes):=match t with
 |Leaf(l,r)=>Fork(Leaf(idle l))(Leaf(idle r))
 |Fork l r=>Fork(expand l)(expand r) end.
Lemma expand_append l r : option_map expand(append l r)=append(option_map expand l)(option_map expand r).
Proof. destruct l,r;reflexivity. Qed.
Lemma trie_expand h ks p :
 option_map expand(trie h ks p)=trie h (fun k=>option_map expand(ks k))p.
Proof. revert p;induction h;intro;[reflexivity|cbn [trie];now rewrite expand_append,!IHh]. Qed.
Lemma trie_layer {A} n (f:list bool->option(rope A)) p :
 trie(S n) f p=trie n (fun k=>append(f(false::k))(f(true::k)))p.
Proof. revert p;induction n;intro;[reflexivity|change(append(trie(S n) f(false::p))(trie(S n) f(true::p))=trie (S n) (fun k=>append(f(false::k))(f(true::k)))p);now rewrite (IHn (false::p)),(IHn (true::p))]. Qed.
Definition parent_bank h (xs:list entry):=trie h (fun k=>option_map Leaf(find_pair k xs)) [].
Theorem sibling_shape h (t:banks) (xs:list entry) :
 NoDup(map fst xs) -> Forall(fun e:entry=>length(fst e)=h)xs ->
 Permutation(opt_contents t)(duplex xs) ->
 returned (S h) t=option_map expand(parent_bank h xs).
Proof.
 intros U Width P;rewrite sorted_shape,trie_layer;unfold parent_bank;rewrite trie_expand.
 apply trie_ext;intros k K;rewrite Nat.add_0_r in K.
 rewrite !(@source_range h xs t U Width P _ k K);destruct(find_pair k xs)as [[l r]|];reflexivity.
Qed.
Print Assumptions sorted_shape.
Print Assumptions sibling_shape.

Fixpoint numbered h start (xs:list(bytes*bytes)) :list entry:=match xs with
 |[]=>[] | p::tl=>(digits h start,p)::numbered h (S start) tl end.
Fixpoint children(xs:list(bytes*bytes)):list bytes:=match xs with
 |[]=>[]|(l,r)::tl=>l::r::children tl end.
Lemma numbered_width h xs : forall i,Forall(fun e:entry=>length(fst e)=h)(numbered h i xs).
Proof. induction xs;intro;constructor;[apply digits_length|apply IHxs]. Qed.
Lemma numbered_ids h xs : forall i,i+length xs<=2^h ->
 map (fun e:entry=>number(fst e)) (numbered h i xs)=seq i (length xs).
Proof. induction xs;intros i C;cbn [length numbered map seq];[reflexivity|].
 cbn [fst];rewrite digits_number by (cbn [length] in C;lia);f_equal;apply IHxs;cbn [length] in C;lia.
Qed.
Lemma numbered_unique h xs i : i+length xs<=2^h -> NoDup(map fst (numbered h i xs)).
Proof. intro C;apply (NoDup_map_inv number);rewrite map_map,numbered_ids by exact C;apply seq_NoDup. Qed.
Lemma double_keys h i : digits (S h)(2*i)=false::digits h i /\
 digits(S h)(S(2*i))=true::digits h i.
Proof. cbn [digits];rewrite Nat.div2_double,Nat.div2_succ_double.
 rewrite Nat.odd_succ,Nat.even_mul,Nat.odd_mul;split;reflexivity.
Qed.
Lemma slots_numbered h xs : forall i,addressed (S h)(2*i)(children xs)=duplex(numbered h i xs).
Proof. induction xs as [|[l r] tl IH];intro;[reflexivity|].
 cbn [addressed numbered duplex children]. destruct(double_keys h i)as [L R];rewrite L,R.
 replace (S(S(2*i))) with (2*S i) by lia;now rewrite IH.
Qed.
Theorem consecutive_siblings h (t:banks) (vs:list(bytes*bytes)) :
 length vs<=2^h -> Permutation (opt_contents t)(addressed(S h)0(children vs)) ->
 returned(S h)t=option_map expand(parent_bank h (numbered h 0 vs)).
Proof. intros C P;apply sibling_shape;[now apply numbered_unique|apply numbered_width|].
 rewrite <-(slots_numbered h vs 0);exact P.
Qed.
Print Assumptions consecutive_siblings.

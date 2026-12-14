From Stdlib Require Import List PeanoNat Compare_dec Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine.
From PTSrk.MM0Compiler.Explicit Require StockDispatch ByteRelease ConversionWire SymbolicWire.
Import ListNotations.

(** Word addresses in the Wasm ordinary-term arena. A cell holds the tag,
    two payload words and the cached volume. Children precede their parent.
    The destination may start at any word inside the discarded proof. *)
Definition heap := nat->nat.
Definition cell (h:heap) p tag x y n (i:nat) :=
 if i=?p then tag else if i=?p+1 then x else if i=?p+2 then y
 else if i=?p+3 then n else h i.
Definition fields (h:heap) p t a b n :=
 h p=t /\ h (p+1)=a /\ h (p+2)=b /\ h (p+3)=n.
Ltac cells := repeat match goal with |-context[?i =? ?j]=>destruct (Nat.eqb_spec i j) end;intuition lia.
Lemma stored h p t a b n : fields (cell h p t a b n) p t a b n.
Proof. unfold fields,cell;repeat split;cells. Qed.
Definition unchanged (x y:heap) a b:=forall i,i<a \/ b<=i -> y i=x i.
Lemma other h p t a b n : unchanged h (cell h p t a b n) p (p+4).
Proof. unfold unchanged,cell;intros;cells. Qed.
Lemma join a b c x y z : a<=b->b<=c->unchanged x y a b->unchanged y z b c->
 unchanged x z a c.
Proof. unfold unchanged;intros;etransitivity;[apply H2|apply H1];lia. Qed.

Definition width (t:tree):=4*size t.
Definition root a t:=a+width t-4.
Definition tag o:=match o with app_tag=>2 |lam_tag=>3|prod_tag=>4 end.
Lemma large t : 4<=width t.
Proof. unfold width;destruct t;cbn [size];lia. Qed.
Lemma binary_width o l r : width (node o l r)=width l+width r+4.
Proof. unfold width;cbn [size];lia. Qed.
Lemma parent a o l r : root a (node o l r)=a+width l+width r.
Proof. unfold root;rewrite binary_width;lia. Qed.
Fixpoint represents (h:heap) a t := match t with
| rank n=>fields h a 0 n 0 1 |index n=>fields h a 1 n 0 1
| symbol n=>fields h a 5 n 0 1
| node o l r=>let b:=a+width l in
 represents h a l /\ represents h b r /\
 fields h (b+width r) (tag o) (root a l) (root b r) (size (node o l r)) end.
Lemma fields_agree h k a t x y n : fields h a t x y n ->
 (forall i,a<=i<a+4->k i=h i) -> fields k a t x y n.
Proof. unfold fields;intros [A [B [C D]]] H;rewrite !H by lia;auto. Qed.
Lemma local_heap t h k a : represents h a t ->
 (forall i,a<=i<a+width t->k i=h i) -> represents k a t.
Proof. revert a;induction t;intros a V A;cbn [represents] in *;
 try (eapply fields_agree;[exact V|exact A]).
 destruct V as [L [R P]];rewrite binary_width in A;split;[eapply IHt1;[exact L|intros;apply A;lia]|].
 split;[eapply IHt2;[exact R|intros;apply A;lia]|eapply fields_agree;[exact P|intros;apply A;lia]]. Qed.
Lemma root_leaf a t : width t=4->root a t=a.
Proof. unfold root;lia. Qed.
Lemma volume t h a : represents h a t -> h(root a t+3)=size t.
Proof. destruct t;cbn [represents];intros H;try (rewrite root_leaf by reflexivity;apply H).
 rewrite parent;apply H. Qed.

Definition tree_cell h p t x y :=cell h p t x y
 (if (2<=?t)&&(t<=?4) then S (h(x+3)+h(y+3)) else 1).
Definition result:Type:=(heap*nat*nat)%type.
(** The right pointer is read after the left recursive call, as in keepTerm.
    This order makes preservation of unread words part of the proof. *)
Fixpoint keep fuel (h:heap) (p d:nat) : option result :=match fuel with
| 0=>None |S f=>let t:=h p in if (2<=?t)&&(t<=?4) then
 match keep f h (h(p+1)) d with Some(h1,x,b)=>
 match keep f h1 (h1(p+2)) b with Some(h2,y,c)=>Some(tree_cell h2 c t x y,c,c+4)
 | _=>None end |_=>None end
 else Some(tree_cell h d t (h(p+1)) 0,d,d+4) end.
Lemma finish h d o l r : represents h d l -> represents h (d+width l) r ->
 let b:=d+width l in let c:=b+width r in let k:=tree_cell h c (tag o) (root d l) (root b r) in
 represents k d (node o l r) /\ unchanged h k c (c+4).
Proof. intros L R;cbn zeta;unfold tree_cell;assert (T:(2<=?tag o)&&(tag o<=?4)=true) by (destruct o;reflexivity).
 rewrite T,(volume _ _ _ L),(volume _ _ _ R).
 set (c:=d+width l+width r);set (k:=cell h c _ _ _ _).
 assert (U:unchanged h k c (c+4)) by apply other.
 split;[cbn [represents];split;[eapply local_heap;[exact L|intros;apply U;unfold c;lia]|]|exact U].
 split;[eapply local_heap;[exact R|intros;apply U;unfold c;lia]|apply stored]. Qed.

Theorem compact t : forall h a d fuel,represents h a t -> d<=a -> size t<=fuel ->
 exists k,keep fuel h (root a t) d=Some(k,root d t,d+width t) /\
 represents k d t /\ unchanged h k d (d+width t).
Proof. induction t;intros h a d [|f] V D F;try (cbn [size] in F;lia).
 all:try (cbn [represents] in V;destruct V as [T [X [Y N]]];
   rewrite !root_leaf by reflexivity;cbn [keep];rewrite T,X;cbn [Nat.leb andb];
   eexists;split;[reflexivity|split;[apply stored|apply other]]).
 destruct V as [L [R [T [X [Y N]]]]];rewrite !parent;cbn [size] in F.
 assert (B:(2<=?tag o)&&(tag o<=?4)=true) by (destruct o;reflexivity).
 destruct (IHt1 h a d f L D ltac:(lia)) as [u [A [L' U]]].
 assert (R1:represents u (a+width t1) t2).
 { eapply local_heap;[exact R|intros;apply U;lia]. }
 destruct (IHt2 u (a+width t1) (d+width t1) f R1 ltac:(lia) ltac:(lia)) as [v [C [R' V]]].
 assert (L2:represents v d t1) by (eapply local_heap;[exact L'|intros;apply V;lia]).
 destruct (finish v d o t1 t2 L2 R') as [P Q].
 cbn [keep];rewrite T,B,X,A,U by lia;rewrite Y,C,binary_width.
 eexists;split;[f_equal;f_equal;lia|split;[exact P|]].
 replace (d+(width t1+width t2+4)) with (d+width t1+width t2+4) by lia.
 eapply join;[| | |exact Q];try lia;eapply join;[| |exact U|exact V];lia. Qed.
Print Assumptions compact.

(** readTerm allocates the same postorder cells as the following fold once
    its prefix decoder has obtained the ordinary tree. *)
Fixpoint place (h:heap) (d:nat) (t:tree) : heap :=match t with
| rank n=>tree_cell h d 0 n 0|index n=>tree_cell h d 1 n 0|symbol n=>tree_cell h d 5 n 0
| node o l r=>let b:=d+width l in let c:=b+width r in
 tree_cell (place (place h d l) b r) c (tag o) (root d l) (root b r) end.
Lemma placed t : forall h d,represents (place h d t) d t /\ unchanged h (place h d t) d (d+width t).
Proof. induction t;intros h d;cbn [place];try (split;[apply stored|apply other]).
 set (u:=place h d t1);set (b:=d+width t1);set (v:=place u b t2).
 destruct (IHt1 h d) as [L U];fold u in L,U.
 destruct (IHt2 u b) as [R V];fold v in R,V.
 assert (L':represents v d t1) by (eapply local_heap;[exact L|intros;apply V;unfold b;lia]).
 destruct (finish v d o t1 t2 L' R) as [P Q];split;[exact P|].
 rewrite binary_width;replace (d+(width t1+width t2+4)) with (b+width t2+4) by (unfold b;lia).
 eapply join;[| | |exact Q];unfold b in *;try lia;eapply join;[| |exact U|exact V];lia. Qed.

Definition is_global h p i:=(h p=?5)&&(h(p+1)=?i).
Lemma global_view t h a i : represents h a t -> (is_global h (root a t) i=true <-> t=symbol i).
Proof. destruct t;intros H;unfold is_global.
 - rewrite root_leaf by reflexivity;destruct H as [T _];rewrite T;cbn;split;discriminate.
 - rewrite root_leaf by reflexivity;destruct H as [T [X _]];rewrite T,X;cbn;rewrite Nat.eqb_eq;split;congruence.
 - rewrite root_leaf by reflexivity;destruct H as [T _];rewrite T;cbn;split;discriminate.
 - rewrite parent;destruct H as [_ [_ [T _]]];rewrite T;destruct o;cbn;split;discriminate. Qed.
Definition product_at (h:heap) p a b:=(h p=?4)&&is_global h (h(p+1)) a&&is_global h (h(p+2)) b.
Lemma product_view t h p a b : represents h p t ->
 (product_at h (root p t) a b=true <-> t=StockDispatch.arrow a b).
Proof. destruct t;intros H;unfold product_at;try (rewrite root_leaf by reflexivity;
 destruct H as [T _];rewrite T;cbn;split;discriminate).
 rewrite parent;destruct H as [L [R [T [X [Y _]]]]];rewrite T,X,Y;destruct o;cbn [tag Nat.eqb andb];
 try (split;discriminate);rewrite andb_true_iff,(global_view _ _ _ a L),(global_view _ _ _ b R).
 unfold StockDispatch.arrow;split;[intros [-> ->];reflexivity|intros [= -> ->];auto]. Qed.
Definition rank_at (h:heap) p:=h p=?0.
Lemma rank_view t h b : represents h b t -> rank_at h (root b t)=
 match t with rank _=>true|_=>false end.
Proof. destruct t;unfold rank_at;intros H;try (rewrite root_leaf by reflexivity;destruct H as [T _];now rewrite T).
 rewrite parent;destruct H as [_ [_ [T _]]];rewrite T;destruct o;reflexivity. Qed.

Record arena:=Arena { mem:heap; top:nat; table:nat; cap:nat; used:nat }.
Definition cache s (G:bank) := used s<=cap s /\ table s+cap s<=top s /\
 forall i,i<used s -> exists b,
   represents (mem s) b (G i) /\ mem s (table s+i)=root b (G i) /\
   b+width (G i)<=top s /\ (b+width (G i)<=table s \/ table s+cap s<=b).
Definition empty d:=Arena (fun _=>0) d 0 0 0.
Lemma starts d G : cache (empty d) G.
Proof. split;[apply le_n|split;[apply Nat.le_0_l|intros;cbn [empty used] in *;lia]]. Qed.
Definition copy (h:heap) old dest n i:=
 if (dest<=?i)&&(i<?dest+n) then h(old+(i-dest)) else h i.
Lemma copied h old d n i : i<n -> copy h old d n (d+i)=h(old+i).
Proof. intros;unfold copy;destruct (Nat.leb_spec d (d+i)), (Nat.ltb_spec (d+i) (d+n));cbn;try lia;f_equal;lia. Qed.
Lemma before h old d n i : i<d->copy h old d n i=h i.
Proof. intros;unfold copy;destruct (Nat.leb_spec d i);cbn;lia. Qed.
Definition reserve s:=if used s=?cap s then
 let n:=StockDispatch.grow StockDispatch.wasm (used s) in
 Arena (copy (mem s) (table s) (top s) (used s)) (top s+n) (top s) n (used s)
 else s.
Lemma reserved s G : cache s G->cache (reserve s) G /\ used (reserve s)<cap (reserve s)
/\ used (reserve s)=used s.
Proof. intros [K [B H]];unfold reserve;destruct (Nat.eqb_spec (used s) (cap s)) as [E|D].
 - pose proof (StockDispatch.growth StockDispatch.wasm (used s)) as [U _].
   cbn [used cap];split;[|auto];unfold cache;cbn [used cap table top mem];split;[lia|split;[lia|]].
   intros i I;destruct (H _ I) as [b [R [P [L S]]]]. exists b;split.
   + eapply local_heap;[exact R|intros;apply before;lia].
   + rewrite copied by assumption;repeat split;auto;lia.
 - split;[unfold cache;auto|lia]. Qed.

Definition put (h:heap) p v i:=if i=?p then v else h i.
Definition retain s skip t :=
 let b:=top s in let a:=b+skip in let h:=place (mem s) a t in
 match keep (size t) h (root a t) b with None=>None|Some(k,p,c)=>
 Some(Arena (put k (table s+used s) p) c (table s) (cap s) (S(used s))) end.
Lemma appended s G skip t : cache s G->used s<cap s->
 exists u, retain s skip t=Some u /\ cache u (store G (used s) t) /\ used u=S(used s)
 /\ top u=top s+width t.
Proof. intros [K [B Old]] Room;unfold retain.
 set (d:=top s);set (a:=d+skip);set (h:=place (mem s) a t).
 destruct (placed t (mem s) a) as [T H];fold h in T,H.
 destruct (compact t h a d (size t) T ltac:(unfold a;lia) ltac:(lia)) as [k [C [R U]]];rewrite C.
 eexists;split;[reflexivity|];split;[|auto].
 unfold cache;cbn [used cap table top mem];split;[lia|split;[unfold d;lia|]];intros i I;unfold store.
 destruct (Nat.eqb_spec i (used s)) as [->|D].
 - exists d;split.
   + eapply local_heap;[exact R|unfold put,d;intros n N;destruct (Nat.eqb_spec n (table s+used s));lia].
   + unfold put;rewrite Nat.eqb_refl;split;auto;split;unfold d;lia.
 - assert (L:i<used s) by lia;destruct (Old i L) as [g [J [P [M S]]]].
   exists g;split.
   + eapply local_heap;[exact J|];intros n N;unfold put;destruct (Nat.eqb_spec n (table s+used s)) as [Z|Z];[lia|].
     rewrite U,H;unfold a,d in *;lia.
   + unfold put;destruct (Nat.eqb_spec (table s+i) (table s+used s)) as [Z|Z];[lia|];rewrite U,H;unfold a,d in *;intuition lia.
Qed.
Print Assumptions appended.

Definition ptr s i:=mem s (table s+i).
Definition wat_test s e:=match e with
| ConversionWire.plain (SymbolicWire.port a b)=>rank_at (mem s) (ptr s a)&&(a=?b)
| ConversionWire.cite j a b=>product_at (mem s) (ptr s j) a b | _=>true end.
Lemma wat_entry s G e : cache s G->ByteRelease.earlier (used s) e=true->
 wat_test s e=StockDispatch.test G e.
Proof. intros [_ [_ V]];destruct e as [[n| |a b]|j a b];cbn [wat_test ByteRelease.earlier StockDispatch.test];auto.
 - rewrite andb_true_iff,!Nat.ltb_lt;intros [A B];destruct (V _ A) as [p [T [P _]]].
   unfold ptr;rewrite P,(rank_view _ _ _ T);destruct (G a);reflexivity.
 - rewrite !andb_true_iff,!Nat.ltb_lt;intros [[J A] B];destruct (V _ J) as [p [T [P _]]].
   unfold ptr;rewrite P;apply Bool.eq_true_iff_eq;rewrite (product_view _ _ _ _ _ T).
   destruct (tree_eq (G j) (StockDispatch.arrow a b));intuition congruence. Qed.

(** skip is the size of the just-decoded proof. Its value has no effect on
    retained statements. The JVM keeps the parsed statement in an ArrayList. *)
Fixpoint wasm (skip:ConversionWire.entry->nat) s es:=match es with []=>true |e::rest=>
 let t:=reserve s in wat_test t e && match retain t (skip e) (StockDispatch.statement e) with
 | Some u=>wasm skip u rest |None=>false end end.
Theorem wasm_loop skip es : forall s G,cache s G -> ByteRelease.scoped (used s) es ->
 wasm skip s es=StockDispatch.check (used s) G es.
Proof. induction es as [|e es IH];intros s G V E;[reflexivity|].
 destruct E as [A R];destruct (reserved _ _ V) as [P [Room Count]].
 cbn [wasm StockDispatch.check];rewrite (wat_entry _ _ _ P) by now rewrite Count.
 destruct (appended _ _ (skip e) (StockDispatch.statement e) P Room) as [u [U [C [N T]]]].
 rewrite U,IH with (G:=store G (used (reserve s)) (StockDispatch.statement e)) by (auto;now rewrite N,Count).
 now rewrite N,Count. Qed.

Definition jvm_bank (xs:list tree) i:=nth i xs (rank 0).
Lemma registered xs t i : jvm_bank (xs++[t]) i = store (jvm_bank xs) (length xs) t i.
Proof. unfold jvm_bank,store;destruct (Nat.eqb_spec i (length xs)) as [->|N].
 - now rewrite nth_middle.
 - destruct (lt_dec i (length xs));[apply app_nth1;assumption|].
   rewrite !nth_overflow by (try rewrite length_app;cbn;lia);reflexivity. Qed.
Fixpoint jvm xs es:=match es with []=>true |e::rest=>
 StockDispatch.demand (jvm_bank xs) e && jvm (xs++[StockDispatch.statement e]) rest end.
Theorem jvm_loop es : forall xs G,(forall i,jvm_bank xs i=G i) ->
 jvm xs es=StockDispatch.check (length xs) G es.
Proof. induction es as [|e es IH];intros xs G B;[reflexivity|].
 cbn [jvm StockDispatch.check];rewrite StockDispatch.one_entry.
 assert (D:StockDispatch.test (jvm_bank xs) e=StockDispatch.test G e)
 by (destruct e as [[n| |a b]|j a b];cbn [StockDispatch.test];now rewrite ?B).
 rewrite D,IH with (G:=store G (length xs) (StockDispatch.statement e)).
 - rewrite length_app;cbn;now rewrite Nat.add_1_r.
 - intro i;rewrite registered;unfold store;destruct Nat.eqb;auto. Qed.
Theorem stock_files xs cr es skip arena_base : ByteRelease.read xs=Some(cr,es) ->
 jvm [] es=StockDispatch.accepted_bytes xs /\
 wasm skip (empty arena_base) es=StockDispatch.accepted_bytes xs.
Proof. intros E;unfold StockDispatch.accepted_bytes;rewrite E;split.
 - apply jvm_loop;intros [|i];reflexivity.
 - apply wasm_loop;[apply starts|exact (proj2 (ByteRelease.accepted_bytes _ _ _ E))]. Qed.
Print Assumptions stock_files.

Fixpoint reserved_words backend n : nat:=match n with 0=>0 |S k=>
 let c:=fst (StockDispatch.allocation backend k) in
 reserved_words backend k + (if k=?c then StockDispatch.grow backend c else 0) end.
Lemma all_tables backend n : reserved_words backend n =
 fst (StockDispatch.allocation backend n)+snd (StockDispatch.allocation backend n).
Proof. induction n as [|k IH];[reflexivity|];cbn [reserved_words StockDispatch.allocation].
 destruct (StockDispatch.allocation backend k) as [c z];cbn in *;
 destruct (Nat.eqb_spec k c);subst;cbn;lia. Qed.
Definition retained_words es:=fold_right (fun e n=>width (StockDispatch.statement e)+n) 0 es.
Theorem linear_storage es :
 retained_words es + reserved_words StockDispatch.wasm (length es)<=64+20*length es.
Proof. assert (B:retained_words es<=12*length es).
 { induction es as [|e es IH];[reflexivity|].
   change (width (StockDispatch.statement e)+retained_words es<=12*S(length es)).
   assert (W:width (StockDispatch.statement e)<=12) by (destruct e as [[n| |a b]|j a b];vm_compute;lia).
   lia. }
 rewrite all_tables;pose proof (StockDispatch.table_cost StockDispatch.wasm (length es)) as K.
 destruct (StockDispatch.allocation StockDispatch.wasm (length es)) as [c z];cbn;lia. Qed.
Print Assumptions linear_storage.

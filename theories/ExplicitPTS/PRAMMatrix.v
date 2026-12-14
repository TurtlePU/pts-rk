From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMExpressions PRAMColumns
  PRAMKernels PRAMPacking GroupedRanges RangeMachine.
Import ListNotations.

(** There is one padded band of use sites, followed by one band of
    declaration pairs for each big-domain ordinal.  The bank of big
    declarations is compacted by a prefix sum and a parallel search.
    Band width is a power of two, so each processor decodes its own
    coordinates using only [Half] and ordinary word arithmetic. *)
Definition lit:=PRAMExpressions.literal.
Definition cell p:=load p index.
Definition add:=binary Plus. Definition sub:=binary Minus. Definition mul:=binary Times.
Definition eq:=binary Same. Definition lt:=binary Smaller.
Definition le a b:=eq (lt b a) (lit 0).
Definition atrow n p e:=column (Put n p e).
Fixpoint shift k e:=match k with 0=>e|S j=>half (shift j e) end.
Lemma shift_bits k m i e:value m i (shift k e)=value m i e/2^k.
Proof. induction k;cbn [shift value];[rewrite Nat.div_1_r;reflexivity|].
 rewrite IHk,Nat.Div0.div_div. f_equal;rewrite Nat.pow_succ_r';lia. Qed.
Lemma shift_safe s k e:safe s e->safe s (shift k e).
Proof. induction k;cbn [shift safe];auto. Qed.
Lemma shift_size k e:size (shift k e)=k+size e.
Proof. induction k;cbn [shift size];lia. Qed.
Definition stride bits:=2^bits.
Definition row_count bits h:=stride bits*(S h).
Definition directory_count:=load 46 (lit 0).
Definition header bits h:=let b:=stride bits in
 [atrow b 211 (mul (lt index directory_count) (lt (lit h) (cell 51)));summed b 211;
  atrow h 212 (add index (lit 1));searched h b 212 211 213].
Definition row_src b:=choose (cell 214) (sub index (mul (cell 214) (lit b))) (cell 53).
Definition row_tgt:=choose (cell 214) (load 213 (sub (cell 214) (lit 1))) (cell 54).
Definition row_width h:=let s:=cell 215 in let t:=cell 216 in let body:=load 52 s in
 mul body (mul (lt s directory_count) (mul (lt t directory_count) (mul (le body (load 51 t))
  (choose (cell 214) (lit 1) (le body (lit h)))))).
Definition coords bits h:=let b:=stride bits in let n:=row_count bits h in
 [atrow n 214 (shift bits index);atrow n 215 (row_src b);atrow n 216 row_tgt;atrow n 217 (row_width h)].
Definition layout bits h:=header bits h++coords bits h.
Definition flag (s:store) h i:=Nat.b2n (i<?s 46 0)*Nat.b2n (h<?s 51 i).
Definition big_id (s:store) bits h j:=ticket (stride bits) h (flag s h) j.
Definition row_keys (s:store) bits h i:=
 let b:=stride bits in let band:=i/b in
 if band=?0 then (s 53 i,s 54 i) else (i mod b,big_id s bits h (band-1)).
Definition lane_count (s:store) bits h i:=
 let '(x,y):=row_keys s bits h i in let body:=s 52 x in
 if (x<?s 46 0) && (y<?s 46 0) && (body<=?s 51 y) && ((negb (i/stride bits=?0)) || (body<=?h))
 then body else 0.
Lemma stride_pos bits:0<stride bits.
Proof. unfold stride;pose proof (Nat.pow_nonzero 2 bits ltac:(lia));lia. Qed.
Lemma small_ordinal bits h i:i<row_count bits h->i/stride bits<=h.
Proof. intro I;apply Nat.lt_succ_r;apply Nat.Div0.div_lt_upper_bound;unfold row_count in I;auto. Qed.
Lemma header_exact bits h s:
 let z:=semantics (header bits h) s in
 (forall i,i<stride bits->z 211 i=prefix (flag s h) (S i)) /\
 (forall j,j<h->z 213 j=big_id s bits h j) /\
 forall p,p<>211->p<>212->p<>213->forall i,z p i=s p i.
Proof.
 intros z;set (b:=stride bits).
 set (flags:=padded b (fun i=>flag s h i)).
 set (inc:=padded b (fun i=>prefix flags (S i))).
 assert (Inc:forall i,i<b->inc i=prefix (flag s h) (S i)).
 { intros i I;unfold inc,padded;rewrite (proj2 (Nat.ltb_lt _ _) I);apply prefix_agrees;intros j J;unfold flags,padded.
   now rewrite (proj2 (Nat.ltb_lt j b) ltac:(lia)). }
 assert (View:forall p i,z p i=
  if 213=?p then padded h (fun j=>lower (S (scan_depth b)) inc (padded h (fun x=>x+1) j) 0 b) i
  else if 212=?p then padded h (fun x=>x+1) i else if 211=?p then inc i else s p i).
 { intros p i;unfold z,header;fold b;cbv beta iota zeta delta [semantics step atrow update assign count port formula];destruct (213=?p),(212=?p),(211=?p);reflexivity. }
 split;[intros i I;rewrite View;apply Inc,I|];split.
 - intros j J;rewrite View;cbn [Nat.eqb];unfold padded;
   rewrite (proj2 (Nat.ltb_lt _ _) J),Nat.add_1_r;unfold big_id,ticket;fold b;apply lower_agrees with (n:=b);auto;lia.
 - intros p A B C i;rewrite View;destruct (Nat.eqb_spec 213 p),(Nat.eqb_spec 212 p),(Nat.eqb_spec 211 p);congruence.
Qed.
Lemma at_self n p e s i:i<n->step (atrow n p e) s p i=value s i e.
Proof. intro I;cbv beta iota zeta delta [atrow step update assign port count formula];unfold padded;now rewrite Nat.eqb_refl,(proj2 (Nat.ltb_lt _ _) I). Qed.
Lemma at_other n p e s q i:p<>q->step (atrow n p e) s q i=s q i.
Proof. intro N;cbv beta iota zeta delta [atrow step update assign port count formula];now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
Lemma choice s i c x y:value s i (choose c x y)=if value s i c=?0 then value s i y else value s i x.
Proof. apply choose_value. Qed.
Lemma le_word s i a b:value s i (le a b)=Nat.b2n (value s i a<=?value s i b).
Proof. cbn [le eq lt lit value calculate];destruct (Nat.ltb_spec (value s i b) (value s i a)), (Nat.leb_spec (value s i a) (value s i b));cbn;auto;lia. Qed.
Lemma coordinates bits h s i:i<row_count bits h->
 let cs:=layout bits h in let z:=semantics cs s in
 z 215 i=fst (row_keys s bits h i) /\z 216 i=snd (row_keys s bits h i) /\z 217 i=lane_count s bits h i.
Proof.
 intros I cs z;set (b:=stride bits);set (q:=row_count bits h);set (head:=semantics (header bits h) s).
 destruct (header_exact bits h s) as [_ [Big Kept]];fold head in Big,Kept.
 set (a:=step (atrow q 214 (shift bits index)) head).
 set (b0:=step (atrow q 215 (row_src b)) a).
 set (c:=step (atrow q 216 row_tgt) b0).
 set (d:=step (atrow q 217 (row_width h)) c).
 assert (B:a 214 i=i/b).
 { unfold a;rewrite at_self by exact I;apply shift_bits. }
 assert (X:b0 215 i=fst (row_keys s bits h i)).
 { unfold b0;rewrite at_self by exact I;unfold row_src;rewrite choice;cbn [value cell sub mul lit calculate];rewrite B.
   unfold row_keys;fold b;destruct (i/b=?0);cbn [fst];[unfold a;rewrite at_other,Kept by lia;reflexivity|].
   rewrite (Nat.Div0.mod_eq i b);f_equal;lia. }
 assert (Y:c 216 i=snd (row_keys s bits h i)).
 { unfold c;rewrite at_self by exact I;unfold row_tgt;rewrite choice;cbn [value cell sub lit calculate];unfold b0;rewrite !at_other by lia;rewrite B.
   unfold row_keys;fold b;destruct (Nat.eqb_spec (i/b) 0) as [Low|High];cbn [snd];unfold a;rewrite at_other by lia.
   - apply Kept;lia.
   - apply Big;pose proof (small_ordinal _ _ _ I);fold b in H;lia. }
 assert (Z:z=d) by reflexivity. rewrite Z;split;[unfold d,c;rewrite !at_other by lia;exact X|];
 split;[unfold d;rewrite at_other by lia;exact Y|].
 unfold d;rewrite at_self by exact I;unfold row_width.
 cbn [mul value];rewrite choice,!le_word;cbn [value cell lt directory_count lit calculate].
 remember (row_keys s bits h i) as keys eqn:E;destruct keys as [src tgt];cbn [fst snd] in X,Y.
 rewrite Y;unfold c;rewrite !at_other by lia;rewrite X;unfold b0;rewrite !at_other by lia;rewrite B.
 unfold a;rewrite !at_other, !Kept by lia.
 unfold lane_count;rewrite <-E;fold b. destruct (Nat.ltb_spec src (s 46 0)),(Nat.ltb_spec tgt (s 46 0)),
   (Nat.leb_spec (s 52 src) (s 51 tgt)),(Nat.eqb_spec (i/b) 0),(Nat.leb_spec (s 52 src) h);cbn;lia.
Qed.
Lemma prefix_block f a t:prefix f (a+t)=prefix f a+prefix (fun j=>f (a+j)) t.
Proof. induction t;[rewrite Nat.add_0_r;cbn;lia|rewrite Nat.add_succ_r;cbn [prefix];lia]. Qed.
Lemma prefix_le f g n:(forall i,i<n->f i<=g i)->prefix f n<=prefix g n.
Proof. induction n;[cbn;auto|intro E;cbn [prefix];specialize (IHn ltac:(intros;apply E;lia));specialize (E n ltac:(lia));lia]. Qed.
Lemma prefix_constant n k:prefix (fun _=>k) n=n*k.
Proof. induction n;cbn [prefix Nat.mul];lia. Qed.
Definition body_weights (s:store) i:=if i<?s 46 0 then s 52 i else 0.
Lemma matrix_capacity bits h s:
 let b:=stride bits in let widths:=lane_count s bits h in
 prefix widths (row_count bits h)<=b*h+h*prefix (body_weights s) b.
Proof.
 intros b widths;assert (Small:forall j,j<b->widths j<=h).
 { intros j J;unfold widths,lane_count,row_keys;fold b;rewrite (Nat.div_small _ _ J).
   cbn [Nat.eqb fst snd negb orb];match goal with |- (if ?guard then _ else _)<=_=>destruct guard eqn:G end;[apply andb_true_iff in G as [_ K];now apply Nat.leb_le|lia]. }
 assert (Large:forall r j,j<b->widths (S r*b+j)<=body_weights s j).
 { intros r j J;unfold widths,lane_count,row_keys;fold b;
   replace (S r*b+j) with (j+(S r)*b) by lia.
   rewrite Nat.div_add by lia;rewrite Nat.Div0.mod_add, (Nat.div_small _ _ J),(Nat.mod_small _ _ J);cbn [Nat.add Nat.eqb negb orb].
   unfold body_weights;destruct (j<?s 46 0);cbn [andb];[match goal with |- (if ?guard then _ else _)<=_=>destruct guard end;lia|lia]. }
 assert (Base:prefix widths b<=b*h) by (rewrite <-prefix_constant;now apply prefix_le).
 assert (B:forall r,prefix widths (S r*b)<=b*h+r*prefix (body_weights s) b).
 { induction r;[rewrite Nat.mul_1_l;cbn [Nat.mul];lia|].
   replace (S (S r)*b) with (S r*b+b) by lia;rewrite prefix_block;
   pose proof (prefix_le (fun j=>widths (S r*b+j)) (body_weights s) b (Large r));nia. }
 unfold row_count;fold b;rewrite Nat.mul_comm;apply B.
Qed.
Lemma layout_safe bits h:Forall (safe_kernel 220) (layout bits h).
Proof.
  unfold layout,coords,header;repeat constructor;try apply shift_safe;
  cbn [safe_kernel allowed safe atrow port formula cell lit add sub mul eq lt le row_src row_tgt row_width directory_count choose];intuition lia.
Qed.
Lemma layout_bounds bits h:let n:=row_count bits h in let cs:=command_list 220 (layout bits h) in
 effort cs<=n*duration (layout bits h) /\time cs<=duration (layout bits h).
Proof.
 intros n cs;apply kernel_bounds;assert (B:=stride_pos bits);unfold layout,header,coords;repeat constructor;
 cbn [atrow fan count];unfold n,row_count in *;nia.
Qed.
Theorem matrix_execute bits h s:let n:=row_count bits h in let cs:=command_list 220 (layout bits h) in
 let z:=run cs s in Forall legal_stage (history cs s) /\effort cs<=n*duration (layout bits h) /\time cs<=duration (layout bits h) /\
 (forall i,i<n->z 215 i=fst (row_keys s bits h i) /\z 216 i=snd (row_keys s bits h i) /\z 217 i=lane_count s bits h i) /\
 prefix (z 217) n<=stride bits*h+h*prefix (body_weights s) (stride bits).
Proof.
 intros n cs z;destruct (kernels_run 220 _ s s (layout_safe bits h) ltac:(intros p P i;reflexivity)) as [L A].
 destruct (layout_bounds bits h) as [W T];split;[exact L|];split;[exact W|];split;[exact T|].
 assert (All:forall i,i<n->z 215 i=fst (row_keys s bits h i) /\z 216 i=snd (row_keys s bits h i) /\z 217 i=lane_count s bits h i).
 { intros i I;unfold z,cs;rewrite !A by lia;apply coordinates,I. }
 split;auto;erewrite prefix_agrees;[apply matrix_capacity|];intros k K;apply (proj2 (proj2 (All k K))).
Qed.

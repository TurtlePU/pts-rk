From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMClosed PRAMNames PRAMTables PRAMViews PRAMCompare PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMRagged PRAMExpand.
Import ListNotations.

(** Each literal consumes one token. A hole compares its target slice
    with the selected candidate using four physical name-table reads. *)
Definition saved_name n lev addr:=choose (lt addr (lit n)) (add (load 304 (add (mul lev (lit n)) addr)) (lit 1)) (lit 0).
Definition eq_ranges n lev left right slack:=
 mul (eq (saved_name n lev left) (saved_name n lev right))
     (eq (saved_name n lev (add left slack)) (saved_name n lev (add right slack))).
Definition token_at n addr:=choose (lt addr (lit n)) (load 96 addr) (lit 0).
Definition bit_for_slot n:=let row:=cell 220 in let pos:=cell 240 in let w:=cell 228 in
 choose w (eq (sub w (lit 1)) (token_at n pos))
 (eq_ranges n (load 236 row) pos (load 234 row) (sub (load 235 row) (load 237 row))).
Definition word_bank w text (s:store):=
 (forall i,i<length text->s 96 i=token_word (nth i text (rank_token 0))) /\
 forall j i,j<=scan_depth (length text)->i<length text->s 304 (j*length text+i)=level_bank w text (j*length text+i).
Lemma read_token text s i a:(forall j,j<length text->s 96 j=token_word (nth j text (rank_token 0)))->
 value s i (token_at (length text) a)=token_word (nth (value s i a) text (rank_token 0)).
Proof.
 intro T;unfold token_at;rewrite choose_value;cbn [lt lit value calculate];destruct (Nat.ltb_spec (value s i a) (length text)) as [I|I];
 cbn [Nat.eqb Nat.b2n];[apply T,I|rewrite nth_overflow by exact I;reflexivity].
Qed.
Lemma read_saved w text s i lev a:PRAMNames.fits w text->word_bank w text s->value s i lev<=scan_depth (length text)->
 value s i (saved_name (length text) lev a)=PRAMNames.padded (block_table w text (value s i lev)) (value s i a).
Proof.
 intros F [T Names] H;unfold saved_name,PRAMNames.padded;rewrite choose_value;cbn [lt lit add mul value calculate];
 rewrite (proj1 (valid_block_table _ _ _ F));destruct (Nat.ltb_spec (value s i a) (length text)) as [I|I];cbn [Nat.b2n Nat.eqb];auto.
 rewrite Names,stored_name by assumption;unfold array;lia.
Qed.
Lemma read_ranges w text s i lev a b slack len:PRAMNames.fits w text->word_bank w text s->
 value s i lev=Nat.log2 len->Nat.log2 len<=scan_depth (length text)->value s i slack=len-2^Nat.log2 len->
 value s i (eq_ranges (length text) lev a b slack)=Nat.b2n (range_query w text (value s i a) (value s i b) len).
Proof.
 intros F T H L D;unfold eq_ranges;cbn [mul eq value calculate];rewrite !read_saved with (w:=w) by (auto || lia);
 cbn [add value calculate];rewrite H,D;unfold range_query;destruct (_=?_),(_=?_);reflexivity.
Qed.
Lemma slot_bit w text s i r ps k target val len:
 PRAMNames.fits w text->word_bank w text s->s 220 i=r->s 228 i=word_at ps k->s 240 i=target+offset len ps k->
 s 234 r=val->s 235 r=len->s 236 r=Nat.log2 len->s 237 r=2^Nat.log2 len->Nat.log2 len<=scan_depth (length text)->
 value s i (bit_for_slot (length text))=Nat.b2n (slot_test w text target val len ps k).
Proof.
 intros F T Row W Pos V Len L Pow Bound;unfold bit_for_slot;rewrite choose_value;cbn [value cell];rewrite W;
 unfold word_at,slot_test;destruct (nth k ps None) as [t|] eqn:Entry;cbn [slot_word Nat.eqb].
 - cbn [value sub lit eq calculate cell];rewrite (read_token _ _ _ _ (proj1 T));cbn [value cell];rewrite Pos,W;
   unfold word_at;rewrite Entry.
   cbn [slot_word];rewrite Nat.sub_1_r;reflexivity.
 - rewrite read_ranges with (w:=w) (len:=len);auto;cbn [value cell sub calculate];rewrite ?Row,?Pos,?V,?Len,?L,?Pow;reflexivity.
Qed.
Definition finish q cap n:=
 [atrow cap 241 (eq (bit_for_slot n) (lit 0));summed cap 241;
  atrow q 242 (mul (cell 238)
    (mul (eq (displacement 239 index (load 218 index)) (cell 224))
         (eq (displacement 241 index (load 218 index)) (lit 0))))].
Definition bad_word n (s:store) i:=Nat.b2n (value s i (bit_for_slot n)=?0).
Lemma finish_value q cap n s r ps w text base val len:
 r<q->let a:=before (s 218) r in let b:=length ps in s 218 r=a+b->a+b<=cap->
 (forall k,k<b->value s (a+k) (bit_for_slot n)=Nat.b2n (slot_test w text base val len ps k))->
 before (s 239) (a+b)-before (s 239) a=offset len ps b->
 let z:=semantics (finish q cap n) s in z 242 r=if row_check w text base (s 224 r) val len ps then s 238 r else 0.
Proof.
 intros R a b End Room Match Width z;set (c:=step (atrow cap 241 (eq (bit_for_slot n) (lit 0))) s).
 set (d:=step (summed cap 241) c).
 assert (Bank:forall i,d 241 i=scanned cap (bad_word n s) i) by (intro;reflexivity).
 assert (Other:forall p,p<>241->forall i,d p i=s p i).
 { intros p P i;unfold d;cbv beta iota zeta delta [step assign];rewrite (proj2 (Nat.eqb_neq 241 p) ltac:(lia));unfold c;apply at_other;lia. }

 unfold z,finish;cbn [semantics];fold c d;rewrite at_self by exact R;unfold displacement;cbn [eq mul sub lit value calculate];
 rewrite !start_value;cbn [value cell];rewrite !Other by lia;repeat rewrite (before_equal (d 218) (s 218)) by (intros;apply Other;lia);repeat rewrite (before_equal (d 239) (s 239)) by (intros;apply Other;lia);fold a;rewrite End,(before_equal (d 239) (s 239) a) by (intros;apply Other;lia);rewrite Width;
 rewrite (before_equal (d 241) (scanned cap (bad_word n s)) (a+b)) by auto.
 rewrite (before_equal (d 241) (scanned cap (bad_word n s)) a) by auto;rewrite relative_prefix by exact Room.
 assert (Bad:prefix (fun j=>bad_word n s (a+j)) b=prefix (indicator_zero (slot_test w text base val len ps)) b).
 { apply prefix_agrees;intros j J;unfold bad_word,indicator_zero;rewrite Match by assumption;
   destruct (slot_test w text base val len ps j);reflexivity. }
 rewrite Bad;unfold row_check;fold b;destruct (offset len ps b=?s 224 r);cbn [andb Nat.b2n Nat.mul];[|lia].
 remember (slot_test w text base val len ps) as f;destruct (Nat.eqb_spec (prefix (indicator_zero f) b) 0).
 - assert (OK:forallb f (seq 0 b)=true) by (apply all_bits,bad_sum_zero;auto).
   rewrite OK;cbn;lia.
 - assert (OK:forallb f (seq 0 b)=false).
   { destruct (forallb f (seq 0 b)) eqn:Q;auto;exfalso;apply n0,bad_sum_zero,all_bits,Q. }
   rewrite OK;cbn;lia.
Qed.

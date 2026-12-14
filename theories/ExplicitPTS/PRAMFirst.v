From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMPattern PairSchedule PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMRagged PRAMPacking RangeMachine GroupedRanges.
Import ListNotations.

(** The first hole after the start of a row is found using a single
    sorted bank of inclusive hole counts. Saturating its offset at the
    row width also handles a hole in a later row and the end sentinel. *)
Definition minimum x y:=choose (lt x y) x y.
Lemma minimum_value s i x y:value s i (minimum x y)=Nat.min (value s i x) (value s i y).
Proof. unfold minimum;rewrite choose_value;cbn [lt value calculate];destruct (Nat.ltb_spec (value s i x) (value s i y));
 cbn [Nat.b2n Nat.eqb];[rewrite Nat.min_l|rewrite Nat.min_r];lia. Qed.
Definition holes q cap:=
 [atrow cap 229 (eq (cell 228) (lit 0));summed cap 229;
  atrow q 230 (add (start 229 (start 218 index)) (lit 1));searched q cap 230 229 231;
  atrow q 232 (minimum (sub (cell 231) (start 218 index)) (cell 217))].
Definition mark (s:store) i:=Nat.b2n (s 228 i=?0).
Lemma sum_at n (f:bank) k:k<=n->
 before (padded n (fun j=>prefix f (S j))) k=prefix f k.
Proof. intros K;destruct k;cbn [before];[reflexivity|];unfold padded;now rewrite (proj2 (Nat.ltb_lt k n) ltac:(lia)). Qed.
Lemma first_search cap flags start len ps: start+len<=cap ->length ps=len ->
 (forall k,k<len->flags (start+k)=Nat.b2n (word_at ps k=?0))->
 let j:=ticket cap 0 flags (prefix flags start) in Nat.min (j-start) len=candidate_pos ps.
Proof.
 intros Room Length Match j;rewrite candidate_pos_exact;pose proof (hole_position_character ps) as C.
 set (key:=prefix flags start).
 assert (Own:forall p,p<cap->(j=p<->prefix flags p<=key<prefix flags (S p))).
 { intros p P;unfold j;fold key;change (ticket cap (S key) flags key=p <->prefix flags p<=key<prefix flags (S p));apply (proj1 (proj2 (owner_spec cap (S key) flags key ltac:(lia))));exact P. }
 assert (Zero:forall k,k<=len->(forall i,i<k->exists t,nth i ps None=Some t)->prefix flags (start+k)=key).
 { induction k;intros K A;[now rewrite Nat.add_0_r|];rewrite Nat.add_succ_r;cbn [prefix];rewrite IHk by (intros;auto with arith).
   rewrite Match by lia;destruct (A k ltac:(lia)) as [t V];unfold word_at;rewrite V;cbn [slot_word Nat.eqb Nat.b2n];lia. }
 destruct (hole_position ps) as [p|] eqn:H.
 - destruct C as [P [Hole Free]];assert (Z:prefix flags (start+p)=key) by (apply Zero;auto;lia).
   assert (J:j=start+p).
   { apply Own;[lia|];cbn [prefix];rewrite Z,Match by lia;unfold word_at;rewrite Hole;cbn;lia. }
   rewrite J;replace (start+p-start) with p by lia;apply Nat.min_l;lia.
 - assert (Z:prefix flags (start+len)=key) by (apply Zero;auto;intros;apply C;lia).
   destruct (Nat.lt_ge_cases j (start+len)) as [Inside|Past].
   + destruct (proj1 (Own j ltac:(lia)) eq_refl) as [_ Stop];pose proof (prefix_mono flags (S j) (start+len) ltac:(lia));lia.
   + rewrite Nat.min_r by lia;lia.
Qed.
Lemma holes_execute q cap s r ps:r<q->let l:=before (s 218) r in let n:=s 217 r in l+n<=cap->length ps=n->
 (forall k,k<n->s 228 (l+k)=word_at ps k)->
 let z:=semantics (holes q cap) s in z 232 r=candidate_pos ps.
Proof.
 intros R l n Room Length Words z;set (marks:=padded cap (mark s)).
 set (inc:=padded cap (fun j=>prefix marks (S j))).
 set (key:=padded q (fun j=>before inc (before (s 218) j)+1)).
 set (hits:=padded q (fun j=>lower (S (scan_depth cap)) inc (key j) 0 cap)).
 set (a:=step (atrow cap 229 (eq (cell 228) (lit 0))) s).
 set (b:=step (summed cap 229) a).
 set (c:=step (atrow q 230 (add (start 229 (start 218 index)) (lit 1))) b).
 set (d:=step (searched q cap 230 229 231) c).
 assert (Key:forall j,c 230 j=key j).
 { intros j;destruct (Nat.lt_ge_cases j q).
   - unfold c;rewrite at_self by auto;cbn [add lit value calculate];rewrite !start_value;cbn [value];unfold key,padded;rewrite (proj2 (Nat.ltb_lt _ _) H);reflexivity.
   - unfold c,key;cbv beta iota zeta delta [step atrow update assign port count formula];rewrite Nat.eqb_refl;unfold padded;rewrite (proj2 (Nat.ltb_ge _ _) H);reflexivity. }
 assert (Hit:d 231 r=ticket cap 0 marks (prefix marks l)).
 { change (padded q (fun i=>lower (S (scan_depth cap)) (c 229) (c 230 i) 0 cap) r=ticket cap 0 marks (prefix marks l)).
   unfold padded;rewrite (proj2 (Nat.ltb_lt _ _) R),Key;unfold key,padded;rewrite (proj2 (Nat.ltb_lt _ _) R);fold l.
   unfold inc;rewrite sum_at by lia;rewrite Nat.add_1_r;unfold ticket;apply lower_agrees with (n:=cap);intros;try lia.
   change (inc i=prefix marks (S i));unfold inc,padded;now rewrite (proj2 (Nat.ltb_lt _ _) H). }
 change (step (atrow q 232 (minimum (sub (cell 231) (start 218 index)) (cell 217))) d 232 r=candidate_pos ps).
 rewrite at_self by exact R;rewrite minimum_value;cbn [sub value cell calculate];rewrite start_value;cbn [value];rewrite Hit.
 change (Nat.min (ticket cap 0 marks (prefix marks l)-l) n=candidate_pos ps).
 apply first_search;auto;intros k K;unfold marks,padded,mark;rewrite (proj2 (Nat.ltb_lt (l+k) cap) ltac:(lia));now rewrite Words by auto.
Qed.
Lemma holes_safe q cap:Forall (safe_kernel 280) (holes q cap).
Proof. unfold holes;repeat constructor;cbn [safe_kernel allowed safe count port formula cell lit add sub start minimum eq lt choose];intuition lia. Qed.
Lemma holes_ticks q cap:duration (holes q cap)<=4000*(scan_depth cap+1).
Proof. unfold holes;cbv beta iota zeta delta [duration fold_right ticks weight formula atrow size cell lit add sub start minimum eq lt choose];lia. Qed.

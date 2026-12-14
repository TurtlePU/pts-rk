From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMNames PRAMCompare PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMExpand PRAMChecks PRAMProbeLevels.
Import ListNotations.

Definition final_phases q cap n:=expansions cap++finish q cap n.
Theorem checked_row q cap text w s r ps:
 let a:=before (s 218) r in let b:=length ps in let base:=s 223 r in let val:=s 234 r in let len:=s 235 r in
 r<q->s 218 r=a+b->a+b<=cap->
 (forall k,k<b->s 220 (a+k)=r /\s 228 (a+k)=word_at ps k)->
 s 236 r=Nat.log2 len->s 237 r=2^Nat.log2 len->Nat.log2 len<=scan_depth (length text)->
 PRAMNames.fits w text->word_bank w text s->
 let z:=semantics (final_phases q cap (length text)) s in
 z 242 r=if row_check w text base (s 224 r) val len ps then s 238 r else 0.
Proof.
 intros a b base val len R End Room Slots Lev Pow Bound F Bank z;set (u:=semantics (expansions cap) s).
 destruct (expansions_value cap s) as [Widths [Pos Keep]];fold u in Widths,Pos,Keep.
 assert (First:before (u 218) r=a) by (destruct r;[reflexivity|cbn [before];rewrite Keep by lia;reflexivity]).
 assert (Width:forall k,k<=b->before (u 239) (a+k)-before (u 239) a=offset len ps k).
 { intros k K;rewrite (before_equal (u 239) (scanned cap (expand_width s)) (a+k)) by auto.
   rewrite (before_equal (u 239) (scanned cap (expand_width s)) a) by auto;rewrite relative_prefix by lia.
   apply (local_width s r);auto. }
 assert (Banks:word_bank w text u) by (destruct Bank as [Token Names];split;intros;rewrite Keep by lia;auto).
 assert (Each:forall k,k<b->value u (a+k) (bit_for_slot (length text))=Nat.b2n (slot_test w text base val len ps k)).
 { intros k K;destruct (Slots k K) as [Owner Word];apply (slot_bit w text u (a+k) r ps k base val len);auto;
    try solve [rewrite Keep by lia;auto].
   rewrite Pos with (row:=r) by (auto || lia);f_equal;apply (local_width s r);auto;lia. }
 unfold z,final_phases;rewrite semantics_cat;fold u.
 pose proof (finish_value q cap (length text) u r ps w text base val len R) as Result.
 rewrite First in Result;cbv zeta in Result;fold b in Result;rewrite Keep in Result by lia.
 rewrite Result;[rewrite !Keep by lia;reflexivity|exact End|exact Room|exact Each|apply Width;lia].
Qed.

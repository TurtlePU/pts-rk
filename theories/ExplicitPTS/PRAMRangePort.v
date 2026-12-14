From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMNames PRAMTables PRAMViews PRAMProgram PRAMScan PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMProbeLevels PRAMChecks PRAMArrows PRAMRetain.
Import ListNotations.

(** All interval-equality queries in the same pass share the materialized
    name levels. Each reads its own two starts and its own length.
    The two empty intervals always compare equal. *)
Definition range_bit n:=choose (cell 235)
 (eq_ranges n (cell 236) (cell 260) (cell 261) (sub (cell 235) (cell 237))) (lit 1).
Definition query q n out:=atrow q 235 (cell 262)::levels q (scan_depth n)++[atrow q out (range_bit n)].
Lemma query_keep q n out s p:p<>235->p<>236->p<>237->p<>out->forall i,semantics (query q n out) s p i=s p i.
Proof. intros A B C D i;unfold query;cbn [semantics];rewrite semantics_cat;cbn [semantics];rewrite at_other,levels_keep,at_other by lia;reflexivity. Qed.
Lemma query_exact q out w text s r: r<q->PRAMNames.fits w text->word_bank w text s->s 262 r<=length text->
 semantics (query q (length text) out) s out r=Nat.b2n (same_range w text (s 260 r) (s 261 r) (s 262 r)).
Proof.
 intros R F T L;set (p:=step (atrow q 235 (cell 262)) s);set (v:=semantics (levels q (scan_depth (length text))) p).
 assert (Len:p 235 r=s 262 r) by (unfold p;rewrite at_self by auto;reflexivity).
 assert (Keep:forall k,k<>235->k<>236->k<>237->forall i,v k i=s k i) by
   (intros;unfold v;rewrite levels_keep by lia;unfold p;now rewrite at_other by lia).
 assert (Size:v 235 r=s 262 r) by (unfold v;rewrite levels_keep by lia;exact Len).
 assert (Bound:Nat.log2 (s 262 r)<=scan_depth (length text)) by (unfold scan_depth;pose proof (Nat.log2_le_mono _ _ L);lia).
 destruct (levels_exact q (scan_depth (length text)) p r R) as [Log Pow];fold v in Log,Pow;rewrite Len,Nat.min_r in Log,Pow by auto.
 unfold query;cbn [semantics];fold p;rewrite semantics_cat;cbn [semantics];fold v;rewrite at_self by auto;unfold range_bit;rewrite choose_value;cbn [cell value];rewrite Size.
 unfold same_range;destruct (s 262 r) as [|j] eqn:E;[reflexivity|];
 cbn [Nat.eqb];rewrite read_ranges with (w:=w) (len:=S j);cbn [cell sub value calculate];auto.
 - rewrite !Keep by lia;reflexivity.
 - destruct T as [Tok Tab];split;intros;rewrite Keep by lia;auto.

Qed.

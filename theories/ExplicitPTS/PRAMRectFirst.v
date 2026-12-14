From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMPattern PRAMRows PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRagged PRAMPieces PRAMFirst PRAMRetain.
Import ListNotations.

Definition prefix_phases q cap:=packing q cap++pieces cap++holes q cap.
Definition body_words (s:store) r ps:=let body:=s 222 r in
 forall k,k<length ps->exists tok,s 96 (body+k)=PRAMNames.token_word tok /\
 word_at ps k=slot_word (local_piece (s 97 body) (tok,s 97 (body+k))).
Lemma pieces_interval cap:interval 225 228 (pieces cap).
Proof. unfold interval,pieces;repeat constructor;cbn [target atrow port];lia. Qed.
Lemma holes_interval q cap:interval 229 232 (holes q cap).
Proof. unfold interval,holes;repeat constructor;cbn [target atrow port];lia. Qed.
Lemma initial_keep q cap s p:(p<218 \/221<p<225 \/232<p)->forall i,semantics (prefix_phases q cap) s p i=s p i.
Proof. intros P i;unfold prefix_phases;rewrite !semantic_app;(rewrite (PRAMRetain.outside _ _ _ p (holes_interval q cap) ltac:(lia)));
 rewrite (PRAMRetain.outside _ _ _ p (pieces_interval cap) ltac:(lia));apply (proj2 (proj2 (pack_store q cap s)));lia. Qed.
Definition first_result s r ps (z:store):=let a:=prefix (s 217) r in
 z 232 r=candidate_pos ps /\before (z 218) r=a /\z 218 r=a+length ps /\
 forall k,k<length ps->z 220 (a+k)=r /\z 228 (a+k)=word_at ps k.
Theorem prepared_row q cap s r ps:
 r<q->prefix (s 217) q<=cap->length ps=s 217 r->body_words s r ps->
 first_result s r ps (semantics (prefix_phases q cap) s).
Proof.
 intros R Room Length Words;set (p:=semantics (packing q cap) s);set (v:=semantics (pieces cap) p);set (z:=semantics (holes q cap) v).
 assert (Pure:semantics (prefix_phases q cap) s=z) by (unfold prefix_phases;now rewrite !semantic_app).
 pose proof (pack_store q cap s) as [Ends [_ Keep]];fold p in Ends,Keep.
 set (a:=prefix (s 217) r).
 assert (Span:a+length ps<=cap) by (pose proof (prefix_mono (s 217) (S r) q ltac:(lia));unfold a;cbn [prefix] in H;lia).
 assert (Last:p 218 r=a+length ps) by (rewrite Ends by auto;unfold a;cbn [prefix];lia).
 assert (Start:before (p 218) r=a) by (destruct r;[reflexivity|cbn [before];apply Ends;lia]).
 assert (Kept:forall port,port<225 \/228<port ->forall j,v port j=p port j) by
   (intros;apply (PRAMRetain.outside _ _ _ port (pieces_interval cap));auto).
 assert (Stable:forall port,port<229 \/232<port->forall j,z port j=v port j) by
   (intros;apply (PRAMRetain.outside _ _ _ port (holes_interval q cap));auto).
 assert (Before:before (v 218) r=a) by (destruct r;[reflexivity|cbn [before] in *;rewrite Kept by lia;exact Start]).
 assert (Width:v 217 r=length ps) by (rewrite Kept,Keep by lia;lia).
 assert (Slots:forall k,k<length ps->v 220 (a+k)=r /\v 228 (a+k)=word_at ps k).
 { intros k K;destruct (pack_at q cap s r k R ltac:(lia) Room) as [Bound [Owner Off]];fold a p in Owner,Off,Bound.
   destruct (Words k K) as [tok [Token Slot]].
   assert (Read:p 96 (p 222 r+k)=PRAMNames.token_word tok) by (rewrite !Keep by lia;exact Token).
   destruct (pieces_execute cap p (a+k) r k Bound Owner Off tok Read) as [_ B];fold v in B.
   split;[rewrite Kept by lia;exact Owner|];rewrite B,!Keep by lia;exact (eq_sym Slot). }
 rewrite Pure;unfold first_result;fold a;split.
 - unfold z;apply holes_execute;[exact R|rewrite Before,Width;exact Span|now rewrite Width|rewrite Before,Width;intros k K;apply (proj2 (Slots k K))].
 - split;[destruct r;[reflexivity|cbn [before] in *;rewrite Stable by lia;exact Before]|];split;
   [rewrite Stable,Kept by lia;exact Last|];intros k K;rewrite !Stable by lia;apply Slots,K.
Qed.

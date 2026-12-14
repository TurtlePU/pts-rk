From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals Streaming PRAMNames PRAMInline PRAMInlineProgram PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRagged PRAMPieces PRAMWords PRAMExpand PRAMOpenOwners.
Import ListNotations.

(** Port 230 holds the expected token at each target slot. The argument
    remains in the shared arena. Exactly one worker writes each generated
    word, including words copied from an open argument. *)
Definition emission cap:=
 [atrow cap 244 (add (load 234 (cell 220)) (cell 243));
  atrow cap 245 (load 96 (cell 244));
  atrow cap 246 (sub (load 97 (cell 244)) (load 97 (load 234 (cell 220))));
  atrow cap 247 (choose (load 228 (cell 242)) (sub (load 228 (cell 242)) (lit 1))
   (lifted_word (cell 245) (cell 246) (load 227 (cell 242))))].
Definition result q cap:=
 [atrow cap 248 (eq (eq (cell 247) (cell 230)) (lit 0));summed cap 248;
  atrow q 249 (mul (le (cell 233) (cell 217))
   (mul (eq (displacement 239 index (load 218 index)) (cell 217))
    (eq (displacement 248 index (load 218 index)) (lit 0))))].
Definition inputs (s:store) row a target arg body:=
 s 217 row=length target /\s 233 row=length body /\s 235 row=length arg /\
 (forall k,k<length target->s 220 (a+k)=row /\s 221 (a+k)=k /\s 230 (a+k)=token_word (nth k target (rank_token 0))) /\
 (forall k,k<length body->k<length target->
  s 228 (a+k)=body_words body k /\s 227 (a+k)=snd (nth k body default_cell)) /\
 (forall j,j<length arg->let pos:=s 234 row in let x:=nth j arg default_cell in
 s 96 (pos+j)=token_word (fst x) /\s 97 (pos+j)-s 97 pos=snd x).
Lemma prefix_width s row a target arg body:
 inputs s row a target arg body ->length body<=length target ->forall k,k<=length target->
 chunk s a k=starts (length arg) body (Nat.min k (length body)).
Proof.
 intros [T [B [Arg [Lane [Slots Read]]]]] Fits k K;rewrite starts_prefix by lia;unfold chunk.
 induction k;[reflexivity|]. cbn [prefix];rewrite IHk by lia;destruct (Lane k ltac:(lia)) as [Own [Off _]];
 unfold widths;rewrite Own,Off,B;destruct (Nat.ltb_spec k (length body)) as [Real|Pad].
 - rewrite !Nat.min_l by lia;cbn [prefix];f_equal;unfold expand_width;rewrite Own,Arg,(proj1 (Slots k Real ltac:(lia)));
   unfold body_words,PRAMInlineProgram.literal,widths_by_size;destruct (instruction _);reflexivity.
 - rewrite !Nat.min_r by lia;lia.
Qed.
Lemma lifted_depth c k:instruction c=inr k->snd c=k.
Proof. destruct c as [[r|j|i|o] h];cbn [instruction snd fst];try discriminate;destruct (i?=h);intro E;try discriminate;congruence. Qed.
Lemma emission_value cap s i row owner off body k arg j:
 i<cap->s 220 i=row->s 242 i=owner->s 243 i=off->s 228 owner=body_words body k->s 227 owner=snd (nth k body default_cell)->
 (forall h,instruction (nth k body default_cell)=inr h->
   s 96 (s 234 row+off)=token_word (fst (nth off arg default_cell)) /\
   s 97 (s 234 row+off)-s 97 (s 234 row)=snd (nth off arg default_cell))->
 k=find_body (length arg) body j->off=j-starts (length arg) body k->
 semantics (emission cap) s 247 i=token_word (generated arg body j).
Proof.
 intros I Row Owner Offset W D A Find Diff;set (p:=step (atrow cap 244 (add (load 234 (cell 220)) (cell 243))) s).
 set (u:=step (atrow cap 245 (load 96 (cell 244))) p);set (v:=step (atrow cap 246 (sub (load 97 (cell 244)) (load 97 (load 234 (cell 220))))) u).
 assert (Pos:p 244 i=s 234 row+off) by (unfold p;rewrite at_self by auto;cbn [add cell value calculate];now rewrite Row,Offset).
 assert (Token:u 245 i=s 96 (s 234 row+off)) by (unfold u;rewrite at_self by auto;cbn [value cell];rewrite Pos;unfold p;now rewrite at_other by lia).
 assert (Depth:v 246 i=s 97 (s 234 row+off)-s 97 (s 234 row)).
 { unfold v;rewrite at_self by auto;cbn [value cell sub calculate];unfold u;rewrite !at_other by lia;rewrite Pos;unfold p;rewrite !at_other by lia;now rewrite Row. }
 assert (Keep:forall q,q<244->forall l,v q l=s q l) by (intros;unfold v,u,p;rewrite !at_other by lia;reflexivity).
 unfold emission;cbn [semantics];fold p u v;rewrite at_self by auto;rewrite choose_value;cbn [value cell];rewrite !Keep,Owner,W by lia.
 unfold generated;rewrite <-Find,<-Diff;unfold body_words,PRAMInlineProgram.literal;destruct (instruction (nth k body default_cell)) as [t|h] eqn:E.
 - cbn [slot_word Nat.eqb];cbn [sub lit value cell calculate];rewrite !Keep,Owner,W by lia;unfold body_words,PRAMInlineProgram.literal;rewrite E;cbn [slot_word];lia.
 - cbn [slot_word Nat.eqb];destruct (A h eq_refl) as [TW DW];destruct (nth off arg default_cell) as [tok dep] eqn:Ax;cbn [fst snd] in TW,DW.
   apply lifted_value;cbn [value cell];[unfold v;rewrite at_other,Token by lia;exact TW|now rewrite Depth|rewrite !Keep,Owner,D by lia;now apply lifted_depth].
Qed.

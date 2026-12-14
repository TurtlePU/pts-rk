From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RAMFrameLanes FrameDriver PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns
  PRAMKernels PRAMMatrix RangeMachine GroupedRanges TreeCount TreeRelocation TreeKeys MachineRun.
Import ListNotations.

Inductive field:=tag_word|arg_word|end_word.
Definition port f:=match f with tag_word=>1|arg_word=>3|end_word=>2 end.
Definition dst f:=match f with tag_word=>16|arg_word=>17|end_word=>18 end.
Definition data f r:=match f with end_word=>limit r|tag_word=>match Framing.code r with Some t=>opcode t|None=>0 end
 |arg_word=>match Framing.code r with Some t=>argument t|None=>0 end end.
Definition read f xs i:=match nth_error xs i with Some r=>data f r|None=>0 end.
Definition inputs xs (s:store):=forall f i,s (port f) i=read f xs i.
Lemma base_tag xs s:inputs xs s->forall i,s 1 i=tags xs i.
Proof. intros M i;transitivity (read tag_word xs i);[apply (M tag_word i)|];unfold read,tags;destruct (nth_error xs i) as [[[t|] e]|];reflexivity. Qed.
Lemma base_end xs s:inputs xs s->forall i,s 2 i=ends xs i.
Proof. intros M i;apply (M end_word i). Qed.
Lemma base_arg xs s:inputs xs s->forall i,s 3 i=args xs i.
Proof. intros M i;transitivity (read arg_word xs i);[apply (M arg_word i)|];unfold read,args;destruct (nth_error xs i) as [[[t|] e]|];reflexivity. Qed.
Definition first:=load 2 (lit 1).
Definition ordinal:=sub (cell 13) (lit 1).
Definition displacement:=choose (lt index first) (sub heightF (add ordinal (lit 1))) (lit 0).
Definition role:=choose (eq index (lit 0)) (lit (opcode Framing.entry))
 (choose (eq index (lit 1)) (lit (opcode emptyFile))
 (choose (mul (lt index first) (eq index (load 11 ordinal))) (lit (opcode ePi)) (lit 0))).
Definition copied f:=let addr:=add index (cell 14) in match f with end_word=>sub (load 2 addr) (cell 14)|_=>load (port f) addr end.
Definition generated n f:=match f with tag_word=>cell 15|arg_word=>lit 0|end_word=>
 choose (eq (cell 15) (lit (opcode Framing.entry))) (lit n)
 (choose (eq (cell 15) (lit (opcode emptyFile))) (lit 2) (load 2 first)) end.
Definition emit_field n f:=atrow n (dst f) (choose (cell 15) (generated n f) (copied f)).
Definition moves n:=[atrow n 14 displacement;atrow n 15 role;emit_field n tag_word;emit_field n arg_word;emit_field n end_word].
Definition synth xs d i:=if i=?0 then opcode Framing.entry else if i=?1 then opcode emptyFile else
 if (i<?ends xs 1)&&(i=?TreeRelocation.key xs d (TreeRelocation.locate xs d i)) then opcode ePi else 0.
Definition delta xs d i:=if i<?ends xs 1 then d-S (TreeRelocation.locate xs d i) else 0.
Lemma locate_bound xs d i:0<length xs->TreeRelocation.locate xs d i<length xs.
Proof.
 intros N;unfold TreeRelocation.locate;assert (B:forall k l r f x,l<=r->lower k f x l r<=r).
 { induction k;intros l r f x I;cbn [lower];auto;destruct (Nat.ltb_spec0 l r);auto;unfold split_at.
   assert (M:l<=l+(r-l)/2<r) by (pose proof (Nat.div_mod (r-l) 2 ltac:(lia));lia).
   destruct (f (l+(r-l)/2)<?x);[apply IHk;lia|eapply Nat.le_trans;[apply IHk|];lia]. }
 pose proof (B (S (scan_depth (length xs))) 0 (length xs) (TreeRelocation.key xs d) (S i) ltac:(lia));lia.
Qed.
Lemma selection xs s:inputs xs s->let n:=length xs in let d:=depth xs in let pre:=semantics (TreeKeys.header n) s in
 let a:=step (atrow n 14 displacement) pre in let b:=step (atrow n 15 role) a in
 (forall i,i<n->b 14 i=delta xs d i /\b 15 i=synth xs d i) /\
 inputs xs b.
Proof.
 intros M n d pre a b;destruct (header_result xs s (base_tag _ _ M) (base_end _ _ M)) as [D [Keys [Lookup Keep]]];fold n d pre in D,Keys,Lookup,Keep.
 assert (First:pre 2 1=ends xs 1) by (rewrite Keep by lia;apply (base_end _ _ M)).
 assert (A:forall i,i<n->a 14 i=delta xs d i).
 { intros i I;unfold a;rewrite at_self by auto;unfold displacement;rewrite choice;cbn [first ordinal cell heightF sub lt add lit value calculate];
   rewrite D,First,Lookup by auto;rewrite nat_branch,Nat.add_1_r;reflexivity. }
 split;[|intros f i;unfold b,a;rewrite !at_other,Keep by (destruct f;discriminate);apply M].
 intros i I;split;[unfold b;rewrite at_other by lia;auto|].
 unfold b;rewrite at_self by auto;unfold role;rewrite !choice;cbn [first ordinal cell heightF sub lt eq add mul lit value calculate];
 unfold a;rewrite !at_other by lia;rewrite First,Lookup,Keys by (auto || (apply locate_bound;lia)).
 unfold synth;rewrite !nat_branch;destruct (i=?0),(i=?1),(i<?ends xs 1),(i=?TreeRelocation.key xs d (TreeRelocation.locate xs d i));reflexivity.
Qed.
Definition observed f (r:option Framing.record):=match r with Some row=>data f row|None=>0 end.
Lemma value_field xs d s f i: inputs xs s ->s 14 i=delta xs d i ->s 15 i=synth xs d i ->
 i<length xs->value s i (choose (cell 15) (generated (length xs) f) (copied f))=
 observed f (relocated xs d i).
Proof.
 intros M Delta Role I;rewrite choice;unfold generated,copied;destruct f;rewrite ?choice;
 cbn [first cell port sub eq add lit value calculate];
 repeat match goal with |-context[s 2 ?j]=>rewrite (base_end _ _ M j) end;
 repeat match goal with |-context[s 1 ?j]=>rewrite (base_tag _ _ M j) end;
 repeat match goal with |-context[s 3 ?j]=>rewrite (base_arg _ _ M j) end;
 rewrite Role,?Delta;unfold synth,relocated,delta;set (j:=TreeRelocation.locate xs d i);
 destruct (i=?0),(i=?1),(i<?ends xs 1),(i=?TreeRelocation.key xs d j);cbn [opcode Nat.eqb Nat.b2n andb Nat.add];try reflexivity;
 rewrite ?Nat.add_0_r,?Nat.sub_0_r;unfold read,ends,tags,args;
 repeat match goal with |-context[nth_error xs ?k]=>destruct (nth_error xs k) as [[[t|] e]|] end;reflexivity.
Qed.
Lemma write_field xs d s f i:inputs xs s ->i<length xs->s 14 i=delta xs d i->s 15 i=synth xs d i->
 step (emit_field (length xs) f) s (dst f) i=observed f (relocated xs d i).
Proof. intros M I D R;unfold emit_field;rewrite at_self by auto;apply value_field;auto. Qed.
Definition keeps xs d s:=inputs xs s /\forall i,i<length xs->s 14 i=delta xs d i /\s 15 i=synth xs d i.
Lemma field_keeps xs d s f:keeps xs d s->keeps xs d (step (emit_field (length xs) f) s).
Proof.
 intros [M R];unfold emit_field;split.
 - intros t i;rewrite at_other by (destruct f,t;discriminate);apply M.
 - intros i I;rewrite !at_other by (destruct f;discriminate);auto.
Qed.
Definition row_program n:=TreeKeys.header n++moves n.
Lemma steps_app ks ls s:semantics (ks++ls) s=semantics ls (semantics ks s).
Proof. revert s;induction ks;intros;cbn [app semantics];auto. Qed.
Theorem moved xs s:inputs xs s->let n:=length xs in let d:=depth xs in let z:=semantics (row_program n) s in
 (forall f i,i<n->z (dst f) i=observed f (relocated xs d i)) /\ z 38 0=d /\z 5 0=s 5 0.
Proof.
 intros M n d z;set (pre:=semantics (TreeKeys.header n) s).
 set (a:=step (atrow n 14 displacement) pre);set (b:=step (atrow n 15 role) a).
 set (t:=step (emit_field n tag_word) b);set (v:=step (emit_field n arg_word) t).
 destruct (selection xs s M) as [R B];fold n pre a b d in R,B.
 assert (Good:keeps xs d b) by (split;auto).
 pose proof (field_keeps xs d b tag_word Good) as K;fold n t in K;
 pose proof (field_keeps xs d t arg_word K) as U;fold n v in U.
 assert (F:forall f m,keeps xs d m ->forall i,i<n->step (emit_field n f) m (dst f) i=observed f (relocated xs d i))
   by (intros f m [P Q] i I;apply write_field;auto;apply Q,I).
 unfold z,row_program;rewrite steps_app;fold pre;change (semantics (moves n) pre) with (step (emit_field n end_word) v).
 split.
 - intros [] i I;[unfold v;unfold emit_field at 1 2;rewrite !at_other by discriminate;apply (F tag_word b Good i I)|
   unfold emit_field at 1;rewrite at_other by discriminate;apply (F arg_word t K i I)|apply (F end_word v U i I)].
 - destruct (header_result xs s (base_tag _ _ M) (base_end _ _ M)) as [H [_ [_ Keep]]];fold n d pre in H,Keep.
   unfold v,t,b,a,emit_field;repeat rewrite at_other by discriminate;split;[exact H|apply Keep;lia].
Qed.
Definition row:=half (half index).
Definition fieldno:=sub index (mul row (lit 4)).
Definition packed:=choose (eq fieldno (lit 0)) (load 16 row)
 (choose (eq fieldno (lit 1)) (load 17 row) (choose (eq fieldno (lit 2)) (load 18 row) (lit 0))).
Definition word_stages n:=row_program n++[atrow 1 39 (load 5 (lit 0));atrow (4*n) 0 packed].
Definition commands n:=command_list 64 (word_stages n).
Lemma row_value m i:value m i row=i/4.
Proof. change (i/2/2=i/4);rewrite Nat.Div0.div_div;reflexivity. Qed.
Lemma field_value m i:value m i fieldno=i mod 4.
Proof. unfold fieldno;cbn [sub mul lit value calculate];rewrite row_value;pose proof (Nat.div_mod i 4 ltac:(lia));lia. Qed.
Lemma packing m i:value m i packed=match i mod 4 with 0=>m 16 (i/4)|1=>m 17 (i/4)|2=>m 18 (i/4)|_=>0 end.
Proof. unfold packed;rewrite !choice;cbn [eq value lit calculate];rewrite row_value,field_value;destruct (i mod 4) as [|[|[|j]]];reflexivity. Qed.
Lemma output_word ys s n i:length ys=n->i<4*n->
 (forall f j,j<n->s (dst f) j=observed f (nth_error ys j))->value s i packed=array (RecordCodec.encode ys) i.
Proof.
 intros N I V;rewrite packing;set (j:=i/4);set (k:=i mod 4).
 assert (J:j<n) by (apply Nat.Div0.div_lt_upper_bound;lia).
 assert (K:k<4) by (apply Nat.mod_upper_bound;lia).
 destruct (nth_error ys j) as [r|] eqn:C;[|apply nth_error_None in C;lia].
 pose proof (V tag_word j J) as T;pose proof (V arg_word j J) as A;pose proof (V end_word j J) as E;rewrite C in T,A,E.
 cbn [dst] in T,A,E;unfold array;pose proof (at_slot ys j r C k K) as W;
 replace (4*j+k) with i in W by (unfold j,k;pose proof (Nat.div_mod i 4 ltac:(lia));lia);rewrite W.
 destruct k as [|[|[|[|k]]]];try lia;rewrite ?T,?A,?E;destruct r as [[u|] e];reflexivity.
Qed.

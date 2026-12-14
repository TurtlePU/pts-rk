From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RecordCodec RAMFrameLanes FrameDriver RecordRequests
 TreeEncoding TreeKeys TreeRelocation TreeMove TreeDriver TreeLandmarks PRAMInputBounds PRAMProgram PRAMState PRAMScan
 PRAMNames PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix MachineRun.
Import ListNotations.

Definition tape n (m:store):=PRAMNames.tabulate (4*n) (m 0).
Lemma size n m:length (tape n m)=4*n.
Proof. apply tabulate_length. Qed.

Lemma finite_move n s i:4*n<=i->run (TreeMove.commands n) s 0 i=0.
Proof.
 intros I;destruct (kernels_run 64 (word_stages n) s s (valid_stages n) (fun _ _ _=>eq_refl)) as [_ K].
 unfold TreeMove.commands;rewrite (K 0 ltac:(lia));unfold word_stages;rewrite steps_app;cbn [semantics].
 set (u:=step (atrow 1 39 (load 5 (lit 0))) (semantics (row_program n) s));
 change ((if i<?4*n then value u i packed else 0)=0);now rewrite (proj2 (Nat.ltb_ge _ _) I).
Qed.
Theorem mark_tape words m:let n:=words/4 in let s:=run (mark words) m in
 forall i,s 0 i=array (tape n s) i.
Proof.
 intros n s i;unfold array;destruct (Nat.lt_ge_cases i (4*n)) as [I|I];[symmetry;apply tabulate_read,I|].
 rewrite nth_overflow by (rewrite size;lia);unfold s,mark;rewrite run_app;fold n.
 destruct (saved n (run (TreeDriver.from_words words) m)) as [_ [_ [Keep _]]];rewrite Keep by lia.
 unfold TreeDriver.from_words;rewrite run_app;apply finite_move,I.
Qed.
Lemma tape_exact n m ws:length ws=4*n->(forall i,m 0 i=array ws i)->tape n m=ws.
Proof.
 intros L A;apply nth_ext with (d:=0) (d':=0);[rewrite size;lia|intros i I;rewrite size in I;unfold tape;rewrite tabulate_read by exact I;apply A].
Qed.

Lemma copied_payload xs b d i r t:inputs_fit b xs->relocated xs d i=Some r->Framing.code r=Some t->argument t<2^b.
Proof.
 intros F;unfold relocated;assert (Z:0<2^b) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 destruct (i=?0), (i=?1), (i<?ends xs 1), (i=?key xs d (locate xs d i));intros V T;
 try solve [injection V as <-;injection T as <-;exact Z].
 all: try solve [apply (F i t);unfold tag_at;now rewrite V].
 all: destruct (nth_error xs (i+(d-S (locate xs d i)))) as [rr|] eqn:C;cbn [option_map] in V;try discriminate;
   injection V as <-;apply (F (i+(d-S(locate xs d i))) t);unfold tag_at;rewrite C;exact T.
Qed.
Lemma scratch_width q bits:let xs:=emit 0 (original q) [] in let ys:=emit 0 (scratch q) [] in
 inputs_fit bits xs->inputs_fit bits ys.
Proof.
 intros xs ys F i t T;assert (L:length ys=length xs) by (unfold xs,ys;rewrite !emitted_size,scratch_size;reflexivity).
 unfold tag_at in T;destruct (nth_error ys i) as [r|] eqn:E;[|discriminate].
 assert (I:i<length xs) by (rewrite <-L;apply nth_error_Some;congruence).
 apply (copied_payload xs bits (length (forward (declarations q))) i r t F);[etransitivity;[exact (scratch_rows q i I)|exact E]|exact T].
Qed.

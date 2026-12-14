From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBounds NetPrecision NetStore NetScheduleBound NetWidthAnalysis NetFormWidth PRAMProgram PRAMState.
Import ListNotations.
Fixpoint additive_expr e:=match e with Const _|Lane|Var _=>True|ReadAt _ a|Half a=>additive_expr a
 |Calc Times _ _=>False|Calc _ a b=>additive_expr a /\additive_expr b|Select c a b=>additive_expr c /\additive_expr a /\additive_expr b end.
Fixpoint additive p:=match p with Publish a b=>additive_expr a /\additive_expr b|Assign _ e t=>additive_expr e /\additive t
 |Branch e a b=>additive_expr e /\additive a /\additive b end.
Lemma word_within x B:x<2^B->word_bits x<=B.
Proof. unfold word_bits;intro X;apply Nat.log2_up_le_pow2;lia. Qed.
Lemma additive_value m h r e B:h<=B->(forall s,m s<=B)->(forall x,r x<=B)->additive_expr e->literals e<2^B->
 peak m h r e<=B+expression_size e.
Proof.
 intros H M R;induction e as [n| |x|a IH|s a IH|op a A b D|c C a A b D];intros X L;cbn [literals]in L;
 cbn [peak expression_size];try solve [pose proof(word_within n B L);cbn [output_width];lia|cbn [output_width];auto with arith].
 - pose proof(output_in_peak m h r a);cbn [output_width];specialize(IH X L);lia.
 - cbn [output_width];specialize(IH X L);specialize(M s);lia.
 - destruct op;cbn [additive_expr]in X;try contradiction;destruct X as [Xa Xb];
   specialize(A Xa ltac:(lia));specialize(D Xb ltac:(lia));
   pose proof(output_in_peak m h r a);pose proof(output_in_peak m h r b);cbn [output_width arithmetic_width];lia.
 - destruct X as [Xc [Xa Xb]];specialize(C Xc ltac:(lia));specialize(A Xa ltac:(lia));specialize(D Xb ltac:(lia));
   pose proof(output_in_peak m h r a);pose proof(output_in_peak m h r b);cbn [output_width];lia. Qed.
Lemma published_needed m h r p:published m h r p<=needed m h r p.
Proof. revert r;induction p;intro widths;cbn [published needed];[pose proof(output_in_peak m h widths value);lia|specialize(IHp(setreg r(output_width m h widths e)widths));lia|specialize(IHp1 widths);specialize(IHp2 widths);lia]. Qed.
Lemma additive_program m h p:additive p->forall B r,h<=B->(forall s,m s<=B)->(forall x,r x<=B)->constants p<2^B->
 needed m h r p<=B+program_size p.
Proof. induction p as [a b|j e p IH|e a IH b J];cbn [additive constants];intros X B r H M R L;cbn [needed program_size].
 - destruct X as [A D];pose proof(additive_value m h r a B H M R A ltac:(lia));pose proof(additive_value m h r b B H M R D ltac:(lia));lia.
 - destruct X as [E G];pose proof(additive_value m h r e B H M R E ltac:(lia))as V;pose proof(output_in_peak m h r e).
   set(C:=B+expression_size e);assert(B<=C)by(unfold C;lia);assert(2^B<=2^C)by(apply Nat.pow_le_mono_r;lia).
   specialize(IH G C (setreg j(output_width m h r e)r) ltac:(lia) ltac:(intros s;specialize(M s);lia)
    ltac:(intro x;specialize(R x);destruct j,x;cbn [setreg];unfold C;lia) ltac:(lia));unfold C in IH;lia.
 - destruct X as [E [G K]];specialize(IH G B r H M R ltac:(lia));specialize(J K B r H M R ltac:(lia));
   pose proof(additive_value m h r e B H M R E ltac:(lia));lia. Qed.
Definition all_small U (b:nat->nat):=forall p,b p<=U.
Definition bounded_run h b cs U:=word_limit h b cs<=U /\all_small U(flow h b cs).
Lemma budget_grows h b cs U V:U<=V->bounded_run h b cs U->bounded_run h b cs V.
Proof. intros L [W F];split;[lia|intros p;specialize(F p);lia]. Qed.
Lemma budget_app h b a c U V:bounded_run h b a U->bounded_run h(flow h b a)c V->U<=V->bounded_run h b(a++c)V.
Proof. intros [W _][X F]L;unfold bounded_run;rewrite limit_app,flow_app;split;[lia|exact F]. Qed.
Definition literal_bound cs B:=Forall(fun c=>constants(lane_program c)<2^B)cs.
Lemma additive_list h cs:Forall(fun c=>additive(lane_program c))cs->forall B b,h<=B->all_small B b ->literal_bound cs B->
 bounded_run h b cs(B+source_size cs).
Proof. induction 1 as [|c tl Add F IH];intros B b H W Lit.
 - cbn [source_size];rewrite Nat.add_0_r;split;[cbn;lia|exact W].
 - inversion Lit as [|d ls Head Tail];subst;set(p:=lane_program c);set(K:=B+program_size p);assert(B<=K)by(unfold K;lia).
   assert(P:needed(incoming_bits b c)h from_zero p<=K)by(apply additive_program;[exact Add|lia|intros [];apply W|intros [];unfold from_zero;lia|exact Head]).
   pose proof(published_needed(incoming_bits b c)h from_zero p)as Y.
   assert(Small:all_small K(after_bits h b c))by(intro i;unfold after_bits;fold p;destruct(_=?_);[lia|specialize(W i);lia]).
   assert(2^B<=2^K)by(apply Nat.pow_le_mono_r;lia).
   assert(L:literal_bound tl K)by(eapply Forall_impl;[|exact Tail];intros d D;change(constants(lane_program d)<2^B)in D;change(constants(lane_program d)<2^K);lia).
   destruct(IH K _ ltac:(lia) Small L)as [Limit Out];unfold bounded_run;cbn [source_size word_limit flow];fold p;unfold K in *;
    split;[lia|intros i;specialize(Out i);lia]. Qed.

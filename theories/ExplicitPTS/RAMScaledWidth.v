From Stdlib Require Import Arith.PeanoNat List Lia.
From PTSrk.ExplicitPTS Require Import PRAMProgram PRAMState MachineRun NetBounds NetPrecision NetStore
 NetWidthAnalysis NetFormWidth NetAdditive.

(** Multiplication by a literal or lane address gains only the width of
    that operand. Tests have one-bit outputs including on inactive lanes. *)
Definition small e:Prop:=match e with Const _|Lane|Calc Smaller _ _|Calc Same _ _|Calc Bit _ _=>True|_=>False end.
Fixpoint linear_expr e:Prop:=match e with
 |Const _|Lane|Var _=>True
 |ReadAt _ a|Half a=>linear_expr a
 |Calc op a b=>linear_expr a /\linear_expr b /\(match op with Times=>small a \/small b|_=>True end)
 |Select c a b=>linear_expr c /\linear_expr a /\linear_expr b end.
Fixpoint linear_program p:Prop:=match p with
 |Publish a b=>linear_expr a /\linear_expr b
 |Assign _ e tail=>linear_expr e /\linear_program tail
 |Branch e a b=>linear_expr e /\linear_program a /\linear_program b end.
Definition linear_code cs:=Forall (fun c=>linear_program (lane_program c)) cs.
Lemma small_result m h r e A:h<=A->1<=A->small e->literals e<2^A->output_width m h r e<=A.
Proof.
 intros H One S L;destruct e as [x| |v|a|q a|op a b|c a b];cbn [small] in S;try contradiction;
 cbn [output_width];auto;[apply word_within,L|destruct op;cbn [small] in S;try contradiction;cbn [arithmetic_width];lia].
Qed.
Lemma linear_peak m h r e A B:h<=A->1<=A->A<=B->(forall s,m s<=B)->(forall x,r x<=B)->
 linear_expr e->literals e<2^A->peak m h r e<=B+A*PRAMProgram.expression_bound e.
Proof.
 intros H One AB M R;induction e as [x| |v|a IH|q a IH|op a IA b IB|c IC a IA b IB];intros X L;cbn [literals] in L.
 - pose proof (word_within x A L);cbn [peak output_width PRAMProgram.expression_bound];nia.
 - cbn [peak output_width PRAMProgram.expression_bound];nia.
 - specialize (R v);cbn [peak output_width PRAMProgram.expression_bound];nia.
 - specialize (IH X L);cbn [peak PRAMProgram.expression_bound output_width];pose proof (output_in_peak m h r a);nia.
 - specialize (IH X L);specialize (M q);cbn [peak PRAMProgram.expression_bound output_width];nia.
 - destruct X as [Xa [Xb S]];specialize (IA Xa ltac:(lia));specialize (IB Xb ltac:(lia)).
   pose proof (output_in_peak m h r a) as U;pose proof (output_in_peak m h r b) as V.
   cbn [peak output_width PRAMProgram.expression_bound];destruct op;cbn [arithmetic_width] in *;try nia.
   destruct S as [S|S];[pose proof (small_result m h r a A H One S ltac:(lia))|pose proof (small_result m h r b A H One S ltac:(lia))];nia.
 - destruct X as [Xc [Xa Xb]];specialize (IC Xc ltac:(lia));specialize (IA Xa ltac:(lia));specialize (IB Xb ltac:(lia)).
   pose proof (output_in_peak m h r a);pose proof (output_in_peak m h r b);
   cbn [peak output_width PRAMProgram.expression_bound];rewrite Nat.mul_succ_r,Nat.mul_add_distr_l,<-Nat.mul_max_distr_l;nia.
Qed.
Lemma linear_needed m h p A:h<=A->1<=A->linear_program p->constants p<2^A->
 forall B r,A<=B->(forall s,m s<=B)->(forall x,r x<=B)->needed m h r p<=B+A*budget p.
Proof.
 intros H One;induction p as [a b|v e tail IH|e a IA b IB];intros X L B r AB M R;cbn [constants] in L;cbn [budget needed].
 - destruct X as [Xa Xb];pose proof (linear_peak m h r a A B H One AB M R Xa ltac:(lia));
   pose proof (linear_peak m h r b A B H One AB M R Xb ltac:(lia));nia.
 - destruct X as [Xe Xt];pose proof (linear_peak m h r e A B H One AB M R Xe ltac:(lia)) as V.
   pose proof (output_in_peak m h r e) as E;set (U:=B+A*PRAMProgram.expression_bound e) in *.
   assert (BU:B<=U) by (unfold U;lia).
   specialize (IH Xt ltac:(lia) U (setreg v (output_width m h r e) r) ltac:(lia)
      ltac:(intro q;specialize (M q);lia) ltac:(intro j;specialize (R j);destruct v,j;cbn [setreg];lia)).
   unfold U in *;nia.
 - destruct X as [Xe [Xa Xb]];specialize (IA Xa ltac:(lia) B r AB M R);specialize (IB Xb ltac:(lia) B r AB M R).
   pose proof (linear_peak m h r e A B H One AB M R Xe ltac:(lia)).
   rewrite Nat.mul_succ_r,Nat.mul_add_distr_l,<-Nat.mul_max_distr_l;nia.
Qed.
Theorem linear_run h cs b A B:linear_code cs->h<=A->1<=A->A<=B->all_small B b->
 literal_bound cs A->bounded_run h b cs (B+A*time cs).
Proof.
 intros Lin H One;revert b B;induction Lin as [|c tl X All IH];intros b B AB M Lit.
 - cbn [time];rewrite Nat.mul_0_r,Nat.add_0_r;split;[cbn;lia|exact M].
 - inversion Lit as [|head rest L T];subst.
   set (U:=B+A*budget (lane_program c));assert (W:needed (incoming_bits b c) h from_zero (lane_program c)<=U).
   { apply linear_needed;auto;[intros [];apply M|intros [];unfold from_zero;lia]. }
   assert (BU:B<=U) by (unfold U;lia).
   assert (F:all_small U (after_bits h b c)).
   { intros p;unfold after_bits;destruct (_=?_);[eapply Nat.le_trans;[apply published_needed|exact W]|specialize (M p);lia]. }
   specialize (IH _ U ltac:(lia) F T);destruct IH as [Limit Small].
   cbn [time word_limit flow];replace (B+A*(budget (lane_program c)+time tl)) with (U+A*time tl) by (unfold U;nia).
   split;[cbn [word_limit];lia|exact Small].
Qed.

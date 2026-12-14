From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBounds NetPrecision NetStore NetScheduleBound NetWidthAnalysis NetFormWidth NetAdditive PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMControllerBounds.
Import ListNotations.

(** Degree counts the dependence on pre-existing bank widths. A Boolean
    has degree zero even if its computation reads a large operand.
    The separate bound for intermediate computations includes both operands. *)
Definition degree_op op x y:=match op with Times=>x+y|Plus=>Nat.max x y|Minus=>x|_=>0 end.
Fixpoint degree e:=match e with literal _|index=>0|load _ _=>1|half a=>degree a|binary op a b=>degree_op op(degree a)(degree b)end.
Fixpoint max_degree e:=match e with literal _|index=>0|load _ a=>Nat.max 1(max_degree a)|half a=>max_degree a
 |binary op a b=>Nat.max(degree(binary op a b))(Nat.max(max_degree a)(max_degree b)) end.
Definition multiplier e:=Nat.max 1 (max_degree e).
Fixpoint immediate_max e:=match e with literal x=>x|index=>0|load _ a|half a=>immediate_max a|binary _ a b=>Nat.max(immediate_max a)(immediate_max b)end.
Lemma degree_bounds op x y p q A B sx sy:1<=A->x<=p*B+sx*A->y<=q*B+sy*A->
 arithmetic_width op x y<=degree_op op p q*B+(1+sx+sy)*A.
Proof. intros One X Y;destruct op;cbn [arithmetic_width degree_op];nia. Qed.
Lemma linear_form e h b A B:h<=A->1<=A->all_small B b->immediate_max e<2^A->
 result_width h b e<=degree e*B+size e*A /\max_bits h b e<=max_degree e*B+size e*A.
Proof.
 intros H One BL;induction e as [x| |p a IH|a IH|op a E c F];intro L;cbn [immediate_max]in L;
 cbn [result_width degree max_bits max_degree size].
 - pose proof(word_within x A L);lia.
 - lia.
 - destruct(IH L)as [R P];specialize(BL p);
   assert(max_degree a*B<=Nat.max 1(max_degree a)*B)by(apply Nat.mul_le_mono_r;lia);
   assert(1*B<=Nat.max 1(max_degree a)*B)by(apply Nat.mul_le_mono_r;lia);nia.
 - destruct(IH L);nia.
 - destruct(E ltac:(lia))as [S0 P],(F ltac:(lia))as [T Q].
   pose proof(degree_bounds op _ _ _ _ A B _ _ One S0 T)as V;split;[exact V|].
   set(d:=Nat.max(degree_op op(degree a)(degree c))(Nat.max(max_degree a)(max_degree c))).
   assert(degree_op op(degree a)(degree c)*B<=d*B /\max_degree a*B<=d*B /\max_degree c*B<=d*B)by
    (unfold d;repeat split;apply Nat.mul_le_mono_r;lia).
   nia. Qed.
Lemma column_bounded scratch op h b A B:allowed scratch op->h<=A->1<=A->all_small B b->immediate_max(formula op)<2^A->
 bounded_run h b(PRAMColumns.code scratch op)(multiplier(formula op)*B+(size(formula op)+1)*A).
Proof. destruct op as[n dest e];intros [Dst Safe] H One BL Lit;cbn [formula]in *;set(U:=multiplier e*B+(size e+1)*A).
 destruct(formula_width n h e scratch b Safe)as [W [R [L F]]];set(t:=flow h b(compile n scratch e))in *.
 destruct(linear_form e h b A B H One BL Lit)as [Value Peak];set(peak0:=max_bits h b e)in *;destruct(includes h b e)as [Ht Rt];fold peak0 in Ht,Rt.
 assert(B<=multiplier e*B)by(rewrite <-(Nat.mul_1_l B)at 1;apply Nat.mul_le_mono_r;unfold multiplier;lia).
 assert(peak0<=U)by(unfold U;assert(max_degree e*B<=multiplier e*B)by(apply Nat.mul_le_mono_r;unfold multiplier;lia);nia).
 unfold bounded_run,PRAMColumns.code;cbn [formula count port];rewrite limit_app,flow_app,map_limit,map_flow;fold t.
 cbn [peak output_width PRAMExpressions.L];unfold wires;cbv beta iota;rewrite R;fold U;split;[lia|].
 intro i;pose proof(put_limit t dest(result_width h b e)i);specialize(F i);specialize(BL i);unfold U in *;nia. Qed.

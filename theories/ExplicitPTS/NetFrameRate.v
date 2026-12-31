From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetUniform NetFraming NetFrameWidth NetEmit NetFrameTemplate NetTemplate NetBounds NetFiniteRun NetProgram NetScheduleBound NetCost NetStore NetALU.
From PTSrk.ExplicitPTS Require Import FrameDriver PRAMState PRAMScan RAMFrameLanes.
Import ListNotations.

(** All constants in the compiled framing program are fixed except its
    lengths, strides and immediate operands. These quantities have no
    effect on the number of nodes of a single scan body or final test. *)
Lemma source_concat xs ys: source_size(xs++ys)=source_size xs+source_size ys.
Proof. induction xs;cbn [source_size List.app];lia. Qed.
Lemma scan_shape n k:source_size(scan_commands n 4 k)<=32*k /\length(scan_commands n 4 k)=k.
Proof. induction k;cbn [scan_commands];[cbn;lia|rewrite source_concat,length_app;cbn [length source_size add_round lane_program PRAMProgram.scan_code program_size expression_size PRAMProgram.ltE PRAMProgram.minusE PRAMProgram.plusE];lia]. Qed.
Definition catalogue_cost:=source_size(prepared 0 Framing.raw).
Lemma driver_shape words k:let n:=words/4 in let cs:=driver words k in source_size cs<=catalogue_cost+32*scan_depth n+20 /\ length cs=scan_depth n+5.
Proof. intros n cs;change cs with (prepared n k++scan_commands n 4 (scan_depth n)++[finish words n]);rewrite !source_concat,!length_app.
 assert(F:source_size(prepared n k)=catalogue_cost) by (destruct k;reflexivity).
 assert(T:source_size [finish words n]<=20) by (unfold finish;destruct (_=?0),n;cbn [source_size lane_program result_code program_size expression_size PRAMProgram.eqE];lia).
 destruct(scan_shape n(scan_depth n));change(length(prepared n k))with 4;cbn [length];lia. Qed.
Record dimensions:=Size {ht:nat;bw:nat;wc:nat}.
Definition fits_input z:=wc z<=2^ht z.
Definition scale z:=1+ht z+bw z.
Definition polynomial (f:dimensions->nat):=exists c d,forall z,fits_input z->f z<=c*scale z^d.
Lemma scale_pos z:0<scale z. Proof. unfold scale;lia. Qed.
Lemma poly_cut f g:polynomial g->(forall z,fits_input z->f z<=g z)->polynomial f.
Proof. intros [c [d G]] H;exists c,d;intros;eapply Nat.le_trans;[apply H|apply G];assumption. Qed.
Lemma poly_const c:polynomial(fun _=>c).
Proof. exists c,0;intros;cbn [Nat.pow];lia. Qed.
Lemma poly_scale:polynomial scale.
Proof. exists 1,1;intros;cbn [Nat.pow];lia. Qed.
Lemma poly_add f g:polynomial f->polynomial g->polynomial(fun z=>f z+g z).
Proof. intros [a [b F]][c [d G]];exists (a+c),(b+d);intros z Z.
 assert(B:scale z^b<=scale z^(b+d))by(apply Nat.pow_le_mono_r;[pose proof(scale_pos z);lia|lia]).
 assert(D:scale z^d<=scale z^(b+d))by(apply Nat.pow_le_mono_r;[pose proof(scale_pos z);lia|lia]).
 rewrite Nat.mul_add_distr_r;apply Nat.add_le_mono;[eapply Nat.le_trans;[apply F,Z|apply Nat.mul_le_mono_l,B]|eapply Nat.le_trans;[apply G,Z|apply Nat.mul_le_mono_l,D]]. Qed.
Lemma poly_mul f g:polynomial f->polynomial g->polynomial(fun z=>f z*g z).
Proof. intros [a [b F]][c [d G]];exists(a*c),(b+d);intros z Z;rewrite Nat.pow_add_r;
 replace(a*c*(scale z^b*scale z^d))with((a*scale z^b)*(c*scale z^d))by nia;apply Nat.mul_le_mono;auto. Qed.
Lemma poly_power f d:polynomial f->polynomial(fun z=>f z^d).
Proof. intros F;induction d;[change(polynomial(fun _=>1));apply poly_const|change(polynomial(fun z=>f z*f z^d));apply poly_mul;assumption]. Qed.
Definition rows z:=wc z/4.
Definition levels z:=scan_depth(rows z).
Lemma levels_within z:fits_input z->levels z<=scale z.
Proof. unfold levels,rows,scale,fits_input,scan_depth;intro Z;assert(wc z/4<=wc z) by(apply Nat.div_le_upper_bound;lia).
 destruct(Nat.eq_dec (wc z/4) 0) as [E|NZ];[rewrite E;cbn;lia|].
 assert(Nat.log2(wc z/4)<=ht z)by(apply Nat.log2_le_mono in Z;rewrite Nat.log2_pow2 in Z by lia;apply Nat.log2_le_mono in H;lia);lia. Qed.
Local Ltac closedpoly :=
 lazymatch goal with
 | |- polynomial (fun z=>@?a z+@?b z)=>apply (poly_add a b);closedpoly
 | |- polynomial (fun z=>@?a z*@?b z)=>apply (poly_mul a b);closedpoly
 | |- polynomial (fun z=>@?a z^?b)=>apply (poly_power a b);closedpoly
 | |- polynomial (fun z=>ht z)=>apply (poly_cut _ scale poly_scale);unfold scale;lia
 | |- polynomial (fun z=>bw z)=>apply (poly_cut _ scale poly_scale);unfold scale;lia
 | |- polynomial (fun z=>levels z)=>apply (poly_cut _ scale poly_scale);apply levels_within
 | _=>first [assumption|apply poly_const]
 end.
Lemma polynomial_setup:polynomial(fun z=>setup_rounds(ht z)(bw z)).
Proof. unfold setup_rounds,arithmetic_bound;closedpoly. Qed.
Lemma polynomial_bound:polynomial(fun z=>bound(rows z)).
Proof. unfold bound;change(polynomial(fun z=>10*(levels z+10)));closedpoly. Qed.
Lemma generator_cost:polynomial(fun z=>generation_fee(bound(rows z))).
Proof.
 apply (poly_cut _ (fun z=>10*overhead 0 (bound(rows z))+10*overhead 0 (bound(rows z))+20*bound(rows z)+30)).
 - pose proof polynomial_bound;unfold overhead;closedpoly.
 - intros z Z;destruct(unit_budget 0(bound(rows z)))as [D W];cbn [Nat.pow] in W;rewrite Nat.mul_1_r in W;unfold generation_fee;lia. Qed.
Lemma polynomial_emission k:polynomial(fun z=>emit_bound k (rows z)).
Proof. pose proof generator_cost;pose proof polynomial_bound;unfold emit_bound,emit_fee;
 change(polynomial(fun z=>(levels z+12)*((stamp k+1)*(generation_fee(bound(rows z))+6*bound(rows z)+30)+5*bound(rows z)+20)));closedpoly. Qed.
Lemma polynomial_framebits:polynomial(fun z=>frame_bits(ht z)(bw z)).
Proof. unfold frame_bits,pre_bits,word_base;closedpoly. Qed.
Lemma polynomial_code k:polynomial(fun z=>code_bound 6 (ht z)(driver(wc z)k)).
Proof. apply (poly_cut _ (fun z=>500*(catalogue_cost+32*levels z+20)+30*(6+5)^2*(levels z+5+1)+20*(ht z+1))).
 - closedpoly.
 - intros z Z;destruct(driver_shape(wc z)k)as [D L];unfold code_bound,levels,rows;rewrite L;lia. Qed.
Theorem polynomial_framing k:exists C d,forall h i words,words<=2^h ->checker_rounds h i k words<=C*(1+h+i)^d.
Proof. assert(P:polynomial(fun z=>checker_rounds(ht z)(bw z)k(wc z))).
 { pose proof polynomial_setup;pose proof(polynomial_emission k);pose proof(polynomial_code k);pose proof polynomial_framebits.
   unfold checker_rounds,rounds_bound,overhead,allocated;fold rows;closedpoly. }
 destruct P as [C [d P]];exists C,d;intros h i words W;exact(P(Size h i words)W). Qed.

From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetProgram NetPrecision NetStore PRAMProgram PRAMState.
Import ListNotations.

(** Bit widths of individual ports and registers. A data-dependent read
    inherits its source port's width even when indexed by a larger word.
    Comparisons always produce one bit and addition gains one bit. *)
Definition word_bits x:=Nat.log2_up(S x).
Lemma fits_bits x:x<2^word_bits x.
Proof. unfold word_bits;assert(S x<=2^Nat.log2_up(S x))by(apply Nat.log2_up_le_pow2;lia);lia. Qed.
Definition arithmetic_width op x y:=match op with
 |Plus=>S(Nat.max x y)|Minus=>x|Times=>x+y|Smaller|Same|Bit=>1 end.
Lemma widens a b x:a<=b->x<2^a->x<2^b.
Proof. intros A B;assert(2^a<=2^b)by(apply Nat.pow_le_mono_r;lia);lia. Qed.
Lemma arithmetic_fits op x y a b:x<2^a->y<2^b->calculate op x y<2^arithmetic_width op a b.
Proof. intros X Y;destruct op;cbn [arithmetic_width calculate].
 - pose proof(widens a (Nat.max a b)x ltac:(lia) X);pose proof(widens b (Nat.max a b)y ltac:(lia) Y);rewrite Nat.pow_succ_r';lia.
 - lia.
 - rewrite Nat.pow_add_r;apply Nat.mul_lt_mono;assumption.
 - destruct(x<?y);cbn;lia.
 - destruct(x=?y);cbn;lia.
 - destruct(Nat.testbit x y);cbn;lia. Qed.
Fixpoint output_width (banks:source->nat) h (regs:registers) e:=match e with
 |Const n=>word_bits n|Lane=>h|Var r=>regs r|Half a=>output_width banks h regs a
 |ReadAt s a=>banks s|Calc op a b=>arithmetic_width op(output_width banks h regs a)(output_width banks h regs b)
 |Select c a b=>Nat.max(output_width banks h regs a)(output_width banks h regs b)end.
Fixpoint peak (banks:source->nat) h regs e:=let w:=output_width banks h regs e in match e with
 |Const _|Lane|Var _=>w|Half a|ReadAt _ a=>Nat.max w(peak banks h regs a)
 |Calc _ a b=>Nat.max w(Nat.max(peak banks h regs a)(peak banks h regs b))
 |Select c a b=>Nat.max w(Nat.max(peak banks h regs c)(Nat.max(peak banks h regs a)(peak banks h regs b)))end.
Definition sound_banks (banks:source->nat)(m:source->nat->nat):=forall s i,m s i<2^banks s.
Definition sound_regs (widths vals:registers):=forall r,vals r<2^widths r.
Lemma upper banks h widths m i r e:sound_banks banks m->i<2^h->sound_regs widths r->
 eval m i r e<2^output_width banks h widths e.
Proof. intros M I R;induction e;cbn [output_width eval];auto using fits_bits,arithmetic_fits.
 - pose proof(Nat.div_le_upper_bound(eval m i r e) 2 (eval m i r e) ltac:(lia) ltac:(lia));lia.
 - destruct(eval m i r e1=?0);eapply widens;[|exact IHe3| |exact IHe2];lia. Qed.
Lemma output_in_peak banks h r e:output_width banks h r e<=peak banks h r e.
Proof. destruct e;cbn [peak];lia. Qed.
Lemma measured_expr banks h widths m i r e:sound_banks banks m->i<2^h->sound_regs widths r->
 expr_width (peak banks h widths e)m i r e.
Proof. intros M I R;induction e;split.
 all:try solve [eapply widens;[apply output_in_peak|apply upper;assumption]].
 all:cbn [peak];repeat match goal with |- _ /\ _=>split end;try exact Logic.I.
 all:eapply expr_weaken;[|eassumption];lia. Qed.
Fixpoint published banks h r p:=match p with
 |Publish a b=>output_width banks h r b
 |Assign j e tail=>published banks h(setreg j(output_width banks h r e)r)tail
 |Branch _ a b=>Nat.max(published banks h r a)(published banks h r b) end.
Fixpoint needed banks h r p:=match p with
 |Publish a b=>Nat.max(peak banks h r a)(peak banks h r b)
 |Assign j e tail=>Nat.max(peak banks h r e)(needed banks h(setreg j(output_width banks h r e)r)tail)
 |Branch e a b=>Nat.max(peak banks h r e)(Nat.max(needed banks h r a)(needed banks h r b)) end.
Lemma regs_written widths r j b x:sound_regs widths r->x<2^b->sound_regs(setreg j b widths)(setreg j x r).
Proof. intros R X k;destruct j,k;cbn [setreg];auto. Qed.
Theorem measured_program banks h m i p: sound_banks banks m->i<2^h->forall widths r,sound_regs widths r->
 program_width(needed banks h widths p)m i r p /\snd(execute m i r p)<2^published banks h widths p.
Proof. intros M I;induction p as [a b|j e p IH|e a IH b J];intros widths r R.
 - cbn [needed published program_width execute snd];split.
   + split;[eapply expr_weaken;[|exact(measured_expr banks h widths m i r a M I R)]|eapply expr_weaken;[|exact(measured_expr banks h widths m i r b M I R)]];lia.
   + exact(upper banks h widths m i r b M I R).
 - cbn [needed published program_width execute];destruct(IH (setreg j(output_width banks h widths e)widths)(setreg j(eval m i r e)r)
    ltac:(apply regs_written;[exact R|exact(upper banks h widths m i r e M I R)]))as [T V];split;[split;[eapply expr_weaken;[|exact(measured_expr banks h widths m i r e M I R)]|eapply prog_weaken;[|exact T]];lia|exact V].
 - cbn [needed published program_width execute];destruct(IH widths r R)as [Ta Va],(J widths r R)as [Tb Vb];split.
   + split;[eapply expr_weaken;[|exact(measured_expr banks h widths m i r e M I R)]|split;[eapply prog_weaken;[|exact Ta]|eapply prog_weaken;[|exact Tb]]];lia.
   + destruct(eval m i r e=?0);eapply widens;[|exact Vb| |exact Va];lia. Qed.
Definition ports_sound (b:nat->nat) (m:store):=forall p i,m p i<2^b p.
Definition incoming_bits (b:nat->nat) c:=fun s=>b (src c s).
Definition from_zero:registers:=fun _=>0.
Definition after_bits h b c:=fun p=>if p=?destination c then published(incoming_bits b c)h from_zero(lane_program c)else b p.
Lemma stage_measure h b m c:ports_sound b m ->width c<=2^h->let W:=needed(incoming_bits b c)h from_zero(lane_program c)in
 (forall i,i<2^h->program_width W (incoming m c)i initialized(lane_program c)) /\ports_sound(after_bits h b c)(transition c m).
Proof. intros M Lane W;assert(R:sound_regs from_zero initialized)by(intro j;change(0<1);lia).
 assert(B:sound_banks(incoming_bits b c)(incoming m c))by(intros [] i;apply M).
 assert(Spec:forall i,i<2^h->program_width W(incoming m c)i initialized(lane_program c)/\
     snd(execute(incoming m c)i initialized(lane_program c))<2^published(incoming_bits b c)h from_zero(lane_program c)).
 { intros i D;apply measured_program;assumption. }
 split;[intros i D;apply Spec,D|]. intros p i;unfold after_bits,transition;destruct(p=?destination c);[|apply M].
 unfold barrier;destruct(find _ _)as [j|]eqn:E.
 - apply find_some in E as [J _];apply in_seq in J;apply Spec;lia.
 - apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia. Qed.
Fixpoint word_limit h b cs:=match cs with []=>0|c::tl=>
 Nat.max(needed(incoming_bits b c)h from_zero(lane_program c))(word_limit h(after_bits h b c)tl)end.
Theorem measured_history h cs:forall b m,ports_sound b m->Forall(fun c=>width c<=2^h)cs->
 forall w,word_limit h b cs<=w ->forall ports, Forall(fun c=>(forall s,src c s<ports)/\destination c<ports)cs->
 Forall legal_stage(history cs m)->valid_schedule ports h w m cs.
Proof. induction cs as [|c tl IH];intros b m B F w Wide ports P H;cbn [valid_schedule];[exact I|].
 inversion F as [|x xs F0 F1];subst;inversion P as [|x xs [L D] P1];subst;inversion H as [|s ss G H1];subst.
 destruct(stage_measure h b m c B F0)as [T M];cbn [word_limit]in Wide;split.
 - unfold valid_command;split;[exact L|split;[exact D|split;[exact F0|split;[intros i I;eapply prog_weaken;[|apply T,I];lia|exact G]]]].
 - eapply IH;[exact M|exact F1|lia|exact P1|exact H1]. Qed.

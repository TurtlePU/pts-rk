From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWidthAnalysis PRAMProgram PRAMState PRAMExpressions PRAMColumns.
Import ListNotations.
Fixpoint flow h (b:nat->nat) cs:=match cs with []=>b|c::tl=>flow h(after_bits h b c)tl end.
Lemma flow_app h a t:forall b,flow h b(a++t)=flow h(flow h b a)t.
Proof. induction a;intros;cbn [flow List.app];auto. Qed.
Lemma limit_app h a t:forall b,word_limit h b(a++t)=Nat.max(word_limit h b a)(word_limit h(flow h b a)t).
Proof. induction a;intros;cbn [word_limit List.app flow];[reflexivity|rewrite IHa;lia]. Qed.
Fixpoint result_width h (b:nat->nat) e:=match e with literal x=>word_bits x|index=>h|load p _=>b p
 |half a=>result_width h b a|binary op a c=>arithmetic_width op(result_width h b a)(result_width h b c)end.
Fixpoint max_bits h (b:nat->nat) e:=match e with literal x=>Nat.max h(word_bits x)|index=>h|load p a=>Nat.max(b p)(max_bits h b a)
 |half a=>max_bits h b a|binary op a c=>Nat.max (result_width h b(binary op a c))(Nat.max(max_bits h b a)(max_bits h b c))end.
Lemma includes h b e:h<=max_bits h b e /\result_width h b e<=max_bits h b e.
Proof. induction e;cbn [result_width max_bits];lia. Qed.
Lemma cap_agree d h e:safe d e->forall a b,(forall p,p<d->a p=b p)->result_width h a e=result_width h b e /\max_bits h a e=max_bits h b e.
Proof. induction e as [| |p e IH|e IH|op e A f B];cbn [safe];intros Safe a b G;[auto|auto| | |].
 - destruct Safe as [I S];destruct(IH S a b G)as [R W];cbn [result_width max_bits];now rewrite G by assumption;rewrite W.
 - apply IH;assumption.
 - destruct Safe as [E F];destruct(A E a b G)as [X Y],(B F a b G)as [Z T];cbn [max_bits result_width];now rewrite X,Y,Z,T. Qed.
Definition put (b:nat->nat)d x:=fun i=>if i=?d then x else b i.
Lemma set_here b d x:put b d x d=x. Proof. unfold put;now rewrite Nat.eqb_refl. Qed.
Lemma set_there b d x i:i<>d->put b d x i=b i. Proof. intro N;unfold put;now rewrite(proj2(Nat.eqb_neq _ _)N). Qed.
Lemma put_limit b d x i:put b d x i<=Nat.max x(b i).
Proof. unfold put;destruct(i=?d);lia. Qed.
Definition wires (b:nat->nat) p q:=fun s=>b(match s with LeftBank=>p|RightBank=>q end).
Lemma map_flow h b n p q d e:
 flow h b[map2 n p q d e]=put b d(output_width(wires b p q)h from_zero e).
Proof. reflexivity. Qed.
Lemma map_limit h b n p q d e:
 word_limit h b[map2 n p q d e]=Nat.max h(peak(wires b p q)h from_zero e).
Proof. change(Nat.max (Nat.max h(peak(wires b p q)h from_zero e)) 0=Nat.max h(peak(wires b p q)h from_zero e));lia. Qed.
Definition outcome b b' d x bound:=b' d=x /\(forall i,i<d->b' i=b i)/\(forall i,b' i<=Nat.max(b i)bound).
Lemma put_outcome b b' d x old cap:(forall i,i<d->b' i=b i)->(forall i,b' i<=Nat.max(b i)old)->
 old<=cap->x<=cap->outcome b (put b' d x)d x cap.
Proof. intros Low L O X;split;[apply set_here|split;[intros i I;rewrite set_there by lia;apply Low,I|intros i;pose proof(put_limit b' d x i);specialize(L i);lia]]. Qed.
Lemma basic b d x cap:x<=cap->outcome b(put b d x)d x cap.
Proof. intro X;eapply put_outcome with(old:=cap);intros;auto;lia. Qed.
Theorem formula_width n h e:forall d b,safe d e->let cs:=compile n d e in let width:=max_bits h b e in
 word_limit h b cs<=width /\outcome b (flow h b cs)d(result_width h b e)width.
Proof.
 induction e as [x| |p a IH|a IH|op a A c C];intros d b Safe cs width;unfold cs;cbn [compile].
 - rewrite map_limit,map_flow;cbn [peak output_width wires];unfold width;cbn [max_bits result_width];split;[lia|apply basic;lia].
 - rewrite map_limit,map_flow;cbn [peak output_width wires];unfold width;cbn [max_bits result_width];split;[lia|apply basic;lia].
 - destruct Safe as [P S];destruct(IH d b S)as [Peak [Value [Low High]]].
   rewrite limit_app,flow_app,map_limit,map_flow;set(t:=flow h b(compile n d a))in *;cbn [peak output_width L R];unfold wires;cbv beta iota;rewrite Value,(Low p P).
   unfold width;cbn [max_bits result_width];destruct(includes h b a)as [H W];split;[lia|eapply put_outcome;[exact Low|exact High|lia|lia]].
 - destruct(IH d b Safe)as [Peak [Value [Low High]]].
   rewrite limit_app,flow_app,map_limit,map_flow;set(t:=flow h b(compile n d a))in *;cbn [peak output_width L R];unfold wires;cbv beta iota;rewrite Value.
   unfold width;cbn [max_bits result_width];destruct(includes h b a)as [H W];split;[lia|eapply put_outcome;[exact Low|exact High|lia|lia]].
 - destruct Safe as [Sa Sc];destruct(A d b Sa)as [Pa [Va [La Ha]]];set(t:=flow h b(compile n d a))in *.
   destruct(C(S d)t(lift_safe d c Sc))as [Pc [Vc [Lc Hc]]];set(u:=flow h t(compile n(S d)c))in *.
   destruct(cap_agree d h c Sc t b La)as [EqVal EqCap];rewrite EqCap in Pc,Hc;rewrite EqVal in Vc.
   rewrite !limit_app,!flow_app,map_limit,map_flow;fold t u;cbn [peak output_width L R];unfold wires;cbv beta iota;rewrite (Lc d ltac:(lia)),Va,Vc.
   unfold width;cbn [max_bits result_width];destruct(includes h b a)as [H A0],(includes h b c)as [_ C0].
   split;[lia|]. eapply put_outcome with(old:=Nat.max(max_bits h b a)(max_bits h b c)).
   + intros i I;rewrite Lc,La by lia;reflexivity.
   + intros i;specialize(Hc i);specialize(Ha i);lia.
   + lia.
   + lia. Qed.

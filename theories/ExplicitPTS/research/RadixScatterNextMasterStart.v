From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion Serial.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextMaster.
From PTSrk.ExplicitPTS.research Require RadixScatterNextTrailInstall RadixScatterNextParallel RadixScatterNextMasterJob RadixScatterNextLinearTrace RadixPorts RadixScatterNextSeams RadixCatalog RadixWork RadixPaddedGather RadixScatterNextCatalogPlan RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixScatterNextParallel. Module G:=RadixScatterNextTrailInstall. Module J:=RadixScatterNextMasterJob. Module C:=D.C. Module U:=RadixScatterNextLinearTrace.
Definition cop x:=Old(D.copier x).
Definition ctl {X:Set}s(ts:list(term symbol X)):=node(Old(D.Ctl s))ts.
Definition obj {X:Set} t:term symbol X:=C.object cop t.
Lemma cop_pol x:positive(cop x)=C.positive x. Proof. apply D.copy_pol. Qed.
Lemma cop_hit p n g:C.table p n=Some g->table(cop p)(cop n)=Some(place cop g).
Proof. intro F;pose proof(D.copy_hit _ _ F)as Q;change(option_map(place Old)(D.table(D.copier p)(D.copier n))=Some(place cop g));rewrite Q;cbn [option_map];rewrite place_twice;reflexivity. Qed.
Lemma source_shape {X:Set} f n vs ww:@obj X(C.package f n vs ww)=J.source f n vs ww.
Proof. change(pair(@C.object _ cop X(C.atlas_form f vs))(pair(C.object cop(C.Word(digits f n)))(C.object cop(C.Word ww)))=J.source f n vs ww);rewrite C.atlas_rep,!C.object_bit;reflexivity. Qed.
Local Abbreviation run:=(U.line positive table).
Lemma previous p n g:D.table p n=Some g->table(Old p)(Old n)=Some(place Old g). Proof. change(D.table p n=Some g->option_map(place Old)(D.table p n)=Some(place Old g));intros ->;reflexivity. Qed.
Lemma cap_run {X:Set} f n(o:term symbol X):0<n<2^f->run(equation(word(digits f n))(ctl(D.Count true)[o]))(2*f+1)
 (equation(ctl(D.Counted(0<?n-1))[word(digits f n);word(D.mask 0 f);gauge(Nat.log2_up n)])o).
Proof. intro F;pose proof(@U.install _ _ _ _ Old D.positive positive D.table table(fun _=>eq_refl)previous(fun _:unit=>o) _ _ _(@D.cap_run unit f n(var tt)F))as K.
 unfold graft,D.c,D.gauge,D.word in K;cbn [place sub_graph rename sub_term map]in K;rewrite !rename_twice,!J.sub_word in K;exact K. Qed.
Lemma bump_mask {X:Set} j f(o:term symbol X):j<f->run(equation(word(D.mask j f))(ctl(D.Bump true)[o]))(2*f+1)(equation(ctl D.TwoMasks[word(D.mask(S j)f);word(D.mask(S j)f)])o).
Proof. intro F;pose proof(@U.install _ _ _ _ Old D.positive positive D.table table(fun _=>eq_refl)previous(fun _:unit=>o) _ _ _(@D.bump_mask unit j f(var tt)F))as K.
 unfold graft,D.c,D.word in K;cbn [place sub_graph rename sub_term map]in K;rewrite !rename_twice,!J.sub_word in K;exact K. Qed.
Fixpoint pending {X:Set}f j k(pkg acc:term symbol X):=match k with 0=>acc|S m=>pending f(S j)m pkg(cons_(pair pkg(word(D.mask(S j)f)))acc)end.
Definition loop {X:Set} f j k(pkg acc o:term symbol X):=equation(gauge k)(ctl D.Loop[pkg;word(D.mask j f);acc;o]).
Definition complete {X:Set} f j k(pkg acc o:term symbol X):=equation(ctl D.Plan[pkg;word(D.mask(j+k)f);pending f j k pkg acc])o.
Local Abbreviation path:=(RAMPortTrace.path positive table).
Local Abbreviation trail:=(P.trail positive table).
Theorem guard_schedule {X:Set} t f n:forall j(acc o:term symbol X),j+n<=f->
 let pkg:=obj t in exists d,trail(loop f j n pkg acc o)d(n*(C.fee t+2*f+4)+1)(complete f j n pkg acc o) /\ d<=n*(C.depth t+2*f+4)+1.
Proof. induction n as[|n IH];intros j acc o F pkg.
 - exists 1;split;[unfold complete;rewrite Nat.add_0_r;apply P.one_closed;reflexivity|lia].
 - set(rest:=ctl D.AppendJob[gauge n;word(D.mask j f);acc;o]);destruct(@G.duplicate _ cop positive table cop_pol cop_hit X t rest)as[dc [Dup D0]];fold pkg in Dup.
   set(next:=ctl D.RowNext[pkg;pkg;gauge n;acc;o]);set(put:=cons_(pair pkg(word(D.mask(S j)f)))acc);destruct(IH(S j)put o ltac:(lia))as[dr [Run R0]].
   exists(1+(dc+(1+(2*f+1+(1+dr)))));split;[|lia].
   replace(S n*(C.fee t+2*f+4)+1)with(1+(C.fee t+(1+(2*f+1+(1+(n*(C.fee t+2*f+4)+1))))))by lia.
   eapply P.append with(d:=1)(w:=1)(h:=equation pkg(node(Old(D.Cop C.Copy))[rest]));[apply P.one_closed;reflexivity|].
   eapply P.append;[exact Dup|]. eapply P.append with(d:=1)(w:=1)(h:=equation(word(D.mask j f))(ctl(D.Bump true)[next]));[apply P.one_closed;reflexivity|].
   eapply P.append;[apply P.unary,bump_mask;lia|]. eapply P.append with(d:=1)(w:=1)(h:=loop f(S j)n pkg put o);[apply P.one_closed;reflexivity|].
   unfold complete;cbn [pending];replace(j+S n)with(S j+n)by lia;exact Run. Qed.
Theorem guard_distribute {X:Set}f n vs ww(o:term symbol X):0<n<2^f->
 let t:=C.package f n vs ww in let k:=Nat.log2_up n in exists d,
 trail(equation(J.source f n vs ww)(ctl D.Begin[o]))d(2*f+4+(k*(C.fee t+2*f+4)+1))(complete f 0 k(J.source f n vs ww)z o) /\d<=2*f+4+(k*(C.depth t+2*f+4)+1).
Proof. intros F t k;assert(K:k<=f)by(unfold k;apply Nat.log2_up_le_pow2;lia).
 destruct(@guard_schedule X t f k 0 z o K)as[d[Run D0]];unfold t in Run;rewrite source_shape in Run;exists(2*f+4+d);split;[|lia].
 replace(2*f+4+d)with(1+(1+(2*f+1+(1+d))))by lia;replace(2*f+4+(k*(C.fee t+2*f+4)+1))with(1+(1+(2*f+1+(1+(k*(C.fee t+2*f+4)+1)))))by lia.
 eapply P.append with(d:=1)(w:=1);[apply P.one_closed;reflexivity|];eapply P.append with(d:=1)(w:=1);[apply P.one_closed;reflexivity|].
 eapply P.append;[apply P.unary,cap_run;assumption|];eapply P.append with(d:=1)(w:=1);[apply P.one_closed;reflexivity|exact Run]. Qed.
Theorem guard_serial {X:Set} ts q b ww(o:term symbol X):RadixCatalog.operands_size ts<=q->0<b->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in let vs:=RadixCatalog.padded_atlas ts in let cap:=length(RadixCatalog.catalog_bank ts) in let J:=RadixCatalog.exponent ts in
 exists d w,trail(equation(J.source f cap vs ww)(ctl D.Begin[o]))d w(complete f 0 J(J.source f cap vs ww)z o) /\ d<=(600+8*b)*(n+1) /\w<=(800+8*b)*(n+1)*Nat.log2_up(n+2).
Proof. intros Fit B0 WW f n vs cap J;set(e:=NetBits.exponent q);pose proof(@I.catalog_scalars ts q 0 Fit)as[E [El [F [_ [_ [P [V N]]]]]]];fold f e vs cap in E,El,F,P,V,N.
 assert(C0:cap=S(RadixCatalog.operands_size ts))by(apply RadixPaddedGather.data_length).
 assert(JE:Nat.log2_up cap=J)by(unfold J,RadixCatalog.exponent;now rewrite C0).
 assert(Jlim:J<=e)by(unfold J,e,RadixCatalog.exponent,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
 pose proof(@RadixScatterNextCatalogPlan.capacity q)as Max;fold f in Max;assert(Cap:0<cap<2^f)by nia.
 destruct(@guard_distribute X f cap vs ww o Cap)as[d[Run D]];rewrite JE in Run,D.
 pose proof(@C.package_fee f cap vs ww)as Work;pose proof(@C.package_depth f cap vs ww)as Span;
 set(t:=C.package f cap vs ww)in *;exists d,(2*f+4+(J*(C.fee t+2*f+4)+1));split;[exact Run|].
 assert(W:length ww=b*e)by(apply WW).
 pose proof(@RadixWork.serial_padding b q B0)as Bits;pose proof(@RadixWork.word_count_le_bits b q B0)as Words;fold e n in Bits,Words.
 assert(JN:J<=Nat.log2_up(n+2))by(unfold J,RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia).
 assert(XS:C.depth t+2*f+4<=3*(6*(q+1)+6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4).
 { apply Nat.add_le_mono_r,Nat.add_le_mono;[eapply Nat.le_trans;[exact Span|];rewrite W;repeat first[apply Nat.le_refl|exact P|exact V|exact F|apply Nat.add_le_mono|apply Nat.mul_le_mono]|apply Nat.mul_le_mono_l,F]. }
 assert(XW:C.fee t+2*f+4<=(4*(8*e)+10)*(6*(q+1))+4*(6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4).
 { apply Nat.add_le_mono_r,Nat.add_le_mono;[eapply Nat.le_trans;[exact Work|];rewrite W;repeat first[apply Nat.le_refl|exact P|exact V|exact F|apply Nat.add_le_mono|apply Nat.mul_le_mono]|apply Nat.mul_le_mono_l,F]. }
 assert(H:1<=Nat.log2_up(n+2))by(change(Nat.log2_up 2<=Nat.log2_up(n+2));apply Nat.log2_up_le_mono;lia).
 assert(EE:e*e<=(q+1)*e)by(apply Nat.mul_le_mono_r,El).
 assert(BE:b*((q+1)*e)<=b*(2*(n+1)))by(apply Nat.mul_le_mono_l,Bits).
 assert(BEE:b*(e*e)<=b*((q+1)*e))by(apply Nat.mul_le_mono_l,EE).
 split.
 - assert(US:d<=2*(8*e)+4+(e*(3*(6*(q+1)+6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4)+1))by(eapply Nat.le_trans;[exact D|];repeat first[apply Nat.le_refl|exact XS|exact F|exact Jlim|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   eapply Nat.le_trans;[exact US|];clear -El Bits E EE BE BEE;nia.
 - assert(UW:2*f+4+(J*(C.fee t+2*f+4)+1)<=2*(8*e)+4+(Nat.log2_up(n+2)*((4*(8*e)+10)*(6*(q+1))+4*(6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4)+1))by(repeat first[apply Nat.le_refl|exact XW|exact F|exact JN|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   eapply Nat.le_trans;[exact UW|].
   set(uu:=(4*(8*e)+10)*(6*(q+1))+4*(6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4).
   assert(Bu:2*(8*e)+4+(uu+1)<=(800+8*b)*(n+1))by(unfold uu;clear -Bits E BE;nia).
   eapply Nat.le_trans;[|apply Nat.mul_le_mono_r;exact Bu];clear -H;nia. Qed.
Theorem schedule {X:Set} t f n:forall j(acc o:term symbol X),j+n<=f->
 let pkg:=obj t in exists d,path(loop f j n pkg acc o)d(n*(C.fee t+2*f+4)+1)(complete f j n pkg acc o) /\ d<=n*(C.depth t+2*f+4)+1.
Proof. intros j acc o F0 pkg;destruct(@guard_schedule X t f n j acc o F0)as[d[R E]];exists d;split;[apply P.actual,R|exact E]. Qed.
Theorem distribute {X:Set}f n vs ww(o:term symbol X):0<n<2^f->
 let t:=C.package f n vs ww in let k:=Nat.log2_up n in exists d,
 path(equation(J.source f n vs ww)(ctl D.Begin[o]))d(2*f+4+(k*(C.fee t+2*f+4)+1))(complete f 0 k(J.source f n vs ww)z o) /\d<=2*f+4+(k*(C.depth t+2*f+4)+1).
Proof. intros F0 t k;destruct(@guard_distribute X f n vs ww o F0)as[d[R E]];exists d;split;[apply P.actual,R|exact E]. Qed.
Theorem serial_distribution {X:Set} ts q b ww(o:term symbol X):RadixCatalog.operands_size ts<=q->0<b->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in let vs:=RadixCatalog.padded_atlas ts in let cap:=length(RadixCatalog.catalog_bank ts) in let J:=RadixCatalog.exponent ts in
 exists d w,path(equation(J.source f cap vs ww)(ctl D.Begin[o]))d w(complete f 0 J(J.source f cap vs ww)z o) /\ d<=(600+8*b)*(n+1) /\w<=(800+8*b)*(n+1)*Nat.log2_up(n+2).
Proof. intros Fit B0 WW f n vs cap Jn;destruct(@guard_serial X ts q b ww o Fit B0 WW)as[d[w[R Bounds]]];exists d,w;split;[apply P.actual,R|exact Bounds]. Qed.
Print Assumptions guard_serial.
Print Assumptions serial_distribution.

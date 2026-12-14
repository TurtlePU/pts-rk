From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetBits RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixVerdictWire RadixVerdictNumbers RadixVerdictRows RadixVerdictPack.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPieceBank RadixOperandScalar RadixCatalogCost RadixCatalogRun RadixScatterNextInputs RadixVerdictRoots RadixCatalogVerdict.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition mathematical x:=RadixVerdictRoots.Root(place_of x)(extent x).
Definition pair_roots(lr:pairing):RadixVerdictRoots.pair:=(mathematical(fst lr),mathematical(snd lr)).
Definition hwidth n:=Nat.log2_up(S n).
Definition amount n w coord rw h:=(n+1)*(6*rw+10*coord+4*w+4*h+62)+2*(coord+rw)+14*h+42.
Definition qrow {A:Set}(x: list bool*list bool):term symbol A:=d QLeaf[word(fst x);word(snd x)].
Lemma indexed_rows {A:Set} coord h xs:forall i,@queries A coord h i xs=map qrow
 (RadixVerdictRoots.directory coord(S h)(2*i)(map pair_roots xs)).
Proof. induction xs as[|[l r0] xs IH];intro i;[reflexivity|];unfold RadixVerdictRoots.directory in *;cbn [queries map pair_roots RadixVerdictRoots.sites RadixScatterNextInputs.numbered_queries fst snd mathematical RadixVerdictRoots.site_of qrow ask].
 replace(S(S(2*i)))with(2*S i)by lia;rewrite <-IH.
 replace(2*i)with(RadixOperandScalar.bitnum false i)by(unfold RadixOperandScalar.bitnum;cbn;lia).
 replace(S(RadixOperandScalar.bitnum false i))with(RadixOperandScalar.bitnum true i)by(unfold RadixOperandScalar.bitnum;cbn;lia);rewrite !RadixOperandScalar.digits_bit;reflexivity. Qed.
Lemma present {A B:Type}(f:A->B)(x:option A)y:option_map f x=Some y->exists z,x=Some z /\ y=f z. Proof. destruct x;try discriminate;intros E;inversion E;eauto. Qed.
Theorem compile {A:Set} w coord rw xs(out next:term symbol A):0<length xs->Forall(ok w)xs->
 let h:=hwidth(length xs)in exists parents targets k,
 pack_rows h xs=Some parents /\ seq_of parents=xs /\height parents<=h /\
 RadixVerdictRoots.packed coord h(map pair_roots xs)=Some targets /\
 U.line pos table(entry w coord rw xs out next)k
 (equation(r Packed[field coord;field rw;verdict coord rw h(tree Query(rmap qrow targets))(tree Length(rmap(lenpair rw)parents))out])next) /\
 k<=amount(length xs)w coord rw h.
Proof. intros N Ok h;set(ks:=@queries A coord h 0 xs);set(ls:=@lenses A rw xs).
 assert(L0:length ls=length xs)by(apply length_map).
 assert(Q0:length ks=2*length xs)by(apply queries_length).
 assert(H:length xs<=2^h)by(unfold h,hwidth;pose proof(@RadixLevelGather.home_space _ xs);lia).
 destruct(@banks A coord rw h ks ls out next ltac:(lia) ltac:(rewrite Nat.pow_succ_r';lia))
 as[lt[qt[bk[Lt[Qt[Pack Cost]]]]]].
 change(pack_rows h(map(@lenpair A rw)xs)=Some lt)in Lt;rewrite RadixScatterNextPieceBank.pack_map in Lt by exact H.
 pose proof(@pack_rows_contents _ h xs H)as Orig;pose proof(@pack_rows_height _ h xs)as HT.
 destruct(pack_rows h xs)as[p|]eqn:P;try discriminate;injection Lt as <-;cbn [opt_contents opt_height]in Orig,HT.
 set(ds:=RadixVerdictRoots.directory coord(S h)0(map pair_roots xs)).
 assert(Row:ks=map(@qrow A)ds)by(apply indexed_rows).
 assert(Size:length ds=2*length xs)by(rewrite Row,length_map in Q0;exact Q0).
 assert(DS:length ds<=2^S h)by(rewrite Size,Nat.pow_succ_r';lia);rewrite Row,(@RadixScatterNextPieceBank.pack_map _ _ (S h)(@qrow A)ds DS) in Qt.
 destruct(present _ _ Qt)as[q[Q ->]].
 set(o:=c CountReturn[field coord;field rw;out;next]).
 destruct(@count A w xs o)as[bs[c0[Count[Norm[Num C0]]]]].
 set(next_:=c StartP[fuel h;out;next]);destruct(@scan A w coord rw h xs Ok 0 next_)as[s[Walk S0]].
 pose proof(@measure A bs(c Starting[roots w xs;field coord;field rw;out;next]))as M.
 assert(W: length bs=h)by(rewrite(size Norm),Num;reflexivity);cbn zeta in M;rewrite W in M.
 rewrite RadixGatherSeed.digits_zero in Walk.
 exists p,q,(c0+S((2*h+1)+S(s+bk)));repeat first [assumption|split].
 - unfold entry;fold o;eapply U.join;[exact Count|];eapply U.fire;[reflexivity|];eapply U.join;[exact M|];eapply U.fire;[reflexivity|];eapply U.join;[exact Walk|exact Pack].
 - unfold amount;change(RadixScatterNextFlatten.home_width(length xs))with h in C0;rewrite L0,Q0 in Cost;nia. Qed.
Lemma serial_charge b q n:0<b->n<=RadixCatalogRun.size_bound q->
 let w:=NetBits.width b q in let h:=hwidth n in let c:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in
 amount n(w+5)c rw h<=2000*(q+1)*(w+5).
Proof. intros B N w h c rw;set(e:=NetBits.exponent q);pose proof(NetBits.exponent_pos q)as E;fold e in E.
 assert(W:w=b*e)by reflexivity;assert(EL:e<=w)by nia.
 pose proof(NetBits.ex_bound q)as[_ P];fold e in P. unfold RadixCatalogRun.size_bound in N.
 assert(H:h<=4+e)by(unfold h,hwidth;apply Nat.log2_up_le_pow2;[lia|rewrite Nat.pow_add_r;change(2^4)with 16;lia]).
 assert(C:c=6+2*e)by reflexivity;assert(R:rw=(b+4)*e)by reflexivity.
 assert(M:(n+1)*(6*rw+10*c+4*(w+5)+4*h+62)<=(10*(q+1))*(6*(5*w)+10*(6+2*w)+4*(w+5)+4*(4+w)+62))by(apply Nat.mul_le_mono;nia).
 unfold amount;nia. Qed.
Print Assumptions compile.
Print Assumptions serial_charge.

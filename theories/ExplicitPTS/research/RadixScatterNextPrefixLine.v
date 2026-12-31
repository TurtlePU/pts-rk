From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames RadixScatterNextResolve RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixRankBits.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextPrefixPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma restore {A:Set} lo hi seen a b c(o:term symbol A):length lo=length hi->
 line(pour seen lo hi a b c o)(2*length lo+2)(ready seen(rev lo++a)(rev hi++b)(rev hi++c)o).
Proof. revert hi a b c;induction lo as[|l lo IH];intros[|h hi]a b c Len;try discriminate.
 - change(2*length(@nil bool)+2)with(1+(1+0));do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length rev];rewrite <-!app_assoc;replace(2*S(length lo)+2)with(S(S(2*length lo+2)))by lia.
   do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);exact(IH hi(l::a)(h::b)(h::c)ltac:(cbn[length]in Len;lia)).
Qed.
Lemma accumulate {A:Set} xs ys car seen a b(o:term symbol A):length xs=length ys->
 let '(zs,outc):=sumword xs ys car in let n:=2*length xs+2 in
 line(sum car seen xs ys a b o)n(pour(seen || existsb(fun x=>x)ys)(rev xs++a)(rev zs++b)[][][]o).
Proof. revert ys car seen a b;induction xs as[|x xs IH];intros[|y ys]car seen a b Len;try discriminate.
 - cbn[sumword existsb rev List.app length Nat.mul Nat.add];rewrite orb_false_r;do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn[sumword];destruct(sumword xs ys(RadixRankBits.carry x y car))as[tail d]eqn:R. cbn[length rev existsb];rewrite <-!app_assoc,orb_assoc.
   replace (2*S(length xs)+2)with(S(S(2*length xs+2)))by lia.
   do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);specialize(IH ys(RadixRankBits.carry x y car)(seen || y)(x::a)(RadixRankBits.digit x y car::b)ltac:(cbn[length]in Len;lia));rewrite R in IH;exact IH.
Qed.
Lemma sum_step {A:Set} f a n(o:term symbol A):a+n<2^f->
 line(sum false false(digits f a)(digits f n)[][]o)(4*f+4)
 (ready(0<?n)(digits f a)(digits f(a+n))(digits f(a+n))o).
Proof. intro Fit;pose proof(@accumulate A (digits f a)(digits f n)false false [][]o ltac:(now rewrite !digits_length))as Run;
 rewrite sum_fields,!digits_length,!app_nil_r,nonzero_digit,digits_number in Run by lia;cbn[orb]in Run.
 pose proof(@restore A (rev(digits f a))(rev(digits f(a+n)))(0<?n) [][][]o ltac:(now rewrite !length_rev,!digits_length))as R.
 rewrite !length_rev,!digits_length,!app_nil_r,!rev_involutive in R.
 replace(4*f+4)with((2*f+2)+(2*f+2))by lia;eapply RadixScatterNextLinearTrace.join;[exact Run|exact R]. Qed.
Lemma drop_word {A:Set} bs(o:term symbol A):line(equation(word bs)(bus Drop[o]))
 (S(length bs))(finished 0 [] o).
Proof. induction bs;[apply RadixScatterNextLinearTrace.once;reflexivity|eapply RadixScatterNextLinearTrace.fire;[reflexivity|exact IHbs]]. Qed.
Theorem scan_view {A:Set} f v :forall pos (o:term symbol A),pos+extent v<2^f->
 let n:=(4*f+8)*length v+f+2 in line(view_start f v pos o)n(finished f(prefix pos v)o).
Proof. induction v as [|[s len]tl IH];intros pos o Bound.
 - cbn [length prefix];rewrite Nat.mul_0_r,Nat.add_0_l;replace(f+2)with(S(S f))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. pose proof(@drop_word A(digits f pos)o)as D;rewrite digits_length in D;exact D.
 - change(pos+(len+extent tl)<2^f)in Bound.
   set(next:=bus After[word(digits f s);rename Sort(RadixScatterNextAtlasStream.view_wire f tl);o]).
   set(span:=Segment pos(pos+len)s). set(saved:=bus Wrap[bus(Slice(0<?len))[word(digits f pos);word(digits f(pos+len));word(digits f s)];o]).
   pose proof(@sum_step A f pos len next ltac:(lia))as Add;specialize(IH(pos+len)saved ltac:(lia)).
   cbn zeta in IH;cbn [length prefix];fold span;replace((4*f+8)*S(length tl)+f+2)with(1+(1+((4*f+4)+(1+((4*f+8)*length tl+f+2+1)))))by lia.
   do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]). eapply RadixScatterNextLinearTrace.join;[exact Add|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. eapply RadixScatterNextLinearTrace.join;[exact IH|]. apply RadixScatterNextLinearTrace.once.
   unfold finished,saved,span;cbn [marked live lower upper source];unfold live;cbn [lower upper];replace(pos<?pos+len)with(0<?len)by(destruct(Nat.ltb_spec 0 len),(Nat.ltb_spec pos(pos+len));try reflexivity;lia);reflexivity.
Qed.
Print Assumptions scan_view.

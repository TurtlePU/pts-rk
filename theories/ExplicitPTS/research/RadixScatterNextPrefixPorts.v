From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames RadixScatterNextResolve RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Fixpoint sumword xs ys c:bytes*bool:=match xs,ys with x::xs,y::ys=>let '(zs,endc):=sumword xs ys(RadixRankBits.carry x y c)in (RadixRankBits.digit x y c::zs,endc)|_,_=>([],c)end.
Lemma sum_facts xs:forall ys c,length xs=length ys->let '(zs,outc):=sumword xs ys c in
 length zs=length xs /\ number zs+2^length xs*Nat.b2n outc=number xs+number ys+Nat.b2n c.
Proof. induction xs as[|x xs IH];intros[|y ys]c E;try discriminate;[cbn;lia|].
 cbn [sumword];specialize(IH ys(RadixRankBits.carry x y c)ltac:(cbn[length]in E;lia));destruct(sumword xs ys(RadixRankBits.carry x y c))as[z d].
 destruct IH as[N A];cbn [length number];rewrite Nat.pow_succ_r',N;pose proof(RadixRankBits.adder x y c);split;lia. Qed.
Lemma sum_fields f a b:a+b<2^f->sumword(digits f a)(digits f b)false=(digits f(a+b),false).
Proof. intro Fit;pose proof(@sum_facts(digits f a)(digits f b)false ltac:(now rewrite !digits_length))as X.
 destruct(sumword(digits f a)(digits f b)false)as[bs o];rewrite digits_length,!digits_number in X by lia;cbn [Nat.b2n]in X.
 destruct o;[cbn[Nat.b2n]in X;lia|];f_equal;apply binary_injective;[rewrite digits_length;lia|rewrite digits_number by lia;cbn[Nat.b2n]in X;lia]. Qed.
Lemma nonzero_digit xs:existsb(fun x:bool=>x)xs=(0<?number xs).
Proof. induction xs as[|[|] xs IH];[reflexivity|cbn [existsb number Nat.b2n orb];lia||reflexivity|]. cbn [existsb number Nat.b2n orb];rewrite IH;destruct(Nat.ltb_spec 0(number xs)),(Nat.ltb_spec 0(0+2*number xs));try reflexivity;lia. Qed.

Inductive cmd:Set:=Scan|Record|ReadLen(c any:bool)|ReadOld(c any len:bool)|OldEnd(any:bool)
 |Pour(any:bool)|PourHigh(any low:bool)|Close(any:bool)|Ready(any:bool)|After|Slice(any:bool)|Wrap|Drop|Done.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd(Ready _)|Cmd(Slice _)|Cmd Done=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd Scan|Cmd Wrap=>2|Cmd Record|Cmd(OldEnd _)|Cmd(Ready _)|Cmd(Slice _)|Cmd After=>3
 |Cmd(ReadLen _ _)|Cmd(ReadOld _ _ _)|Cmd(Close _)=>4|Cmd(Pour _)|Cmd(PourHigh _ _)=>5|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set}b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(Sort RadixPorts.Branch)[head;tail].
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort RadixPorts.Branch,Cmd Scan=>Some(equation(v 0)(bus Record[v 2;v 1;v 3]))
 |Sort RadixPorts.EndKey,Cmd Scan=>Some(equation(v 0)(bus Drop[v 1]))
 |Sort RadixPorts.Single,Cmd Record=>Some(equation(v 1)(bus(ReadLen false false)[v 2;z;z;bus After[v 0;v 3;v 4]]))
 |Sort(RadixPorts.Digit l),Cmd(ReadLen c seen)=>Some(equation(v 1)(bus(ReadOld c(seen || l)l)[v 0;v 2;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd(ReadLen _ seen)=>Some(equation(v 0)(bus(OldEnd seen)[v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit b),Cmd(ReadOld c seen l)=>Some(equation(v 1)(bus(ReadLen(RadixRankBits.carry b l c)seen)[v 0;bit b(v 2);bit(RadixRankBits.digit b l c)(v 3);v 4]))
 |Sort RadixPorts.EndKey,Cmd(OldEnd seen)=>Some(equation(v 0)(bus(Pour seen)[v 1;z;z;z;v 2]))
 |Sort(RadixPorts.Digit b),Cmd(Pour seen)=>Some(equation(v 1)(bus(PourHigh seen b)[v 0;v 2;v 3;v 4;v 5]))
 |Sort RadixPorts.EndKey,Cmd(Pour seen)=>Some(equation(v 0)(bus(Close seen)[v 1;v 2;v 3;v 4]))
 |Sort(RadixPorts.Digit b),Cmd(PourHigh seen l)=>Some(equation(v 1)(bus(Pour seen)[v 0;bit l(v 2);bit b(v 3);bit b(v 4);v 5]))
 |Sort RadixPorts.EndKey,Cmd(Close seen)=>Some(equation(bus(Ready seen)[v 0;v 1;v 2])(v 3))
 |Cmd(Ready seen),Cmd After=>Some(equation(v 4)(bus Scan[v 2;bus Wrap[bus(Slice seen)[v 0;v 1;v 3];v 5]]))
 |Cmd Done,Cmd Wrap=>Some(equation(bus Done[cell(v 1)(v 0)])(v 2))
 |Sort(RadixPorts.Digit _),Cmd Drop=>Some(equation(v 0)(bus Drop[v 1]))
 |Sort RadixPorts.EndKey,Cmd Drop=>Some(equation(bus Done[z])(v 0))|_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?5)end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 5.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename Sort(@RadixPorts.bits A bs).
Definition pour {A:Set} seen l h a b c(o:term symbol A):=equation(word l)(bus(Pour seen)[word h;word a;word b;word c;o]).
Definition sum {A:Set} car seen x y a b(o:term symbol A):=equation(word y)(bus(ReadLen car seen)[word x;word a;word b;o]).
Definition ready {A:Set} seen a b c(o:term symbol A):=equation(bus(Ready seen)[word a;word b;word c])o.
Lemma restore {A:Set} lo hi seen a b c(o:term symbol A):length lo=length hi->
 RAMPortTrace.path positive table(pour seen lo hi a b c o)(2*length lo+2)(2*length lo+2)(ready seen(rev lo++a)(rev hi++b)(rev hi++c)o).
Proof. revert hi a b c;induction lo as[|l lo IH];intros[|h hi]a b c Len;try discriminate.
 - change(2*length(@nil bool)+2)with(1+(1+0));do 2(eapply step with(v:=1);[apply firing;reflexivity|]);constructor.
 - cbn [length rev];rewrite <-!app_assoc;replace(2*S(length lo)+2)with(S(S(2*length lo+2)))by lia.
   do 2(eapply step with(v:=1);[apply firing;reflexivity|]);exact(IH hi(l::a)(h::b)(h::c)ltac:(cbn[length]in Len;lia)).
Qed.
Lemma accumulate {A:Set} xs ys car seen a b(o:term symbol A):length xs=length ys->
 let '(zs,outc):=sumword xs ys car in let n:=2*length xs+2 in
 RAMPortTrace.path positive table(sum car seen xs ys a b o)n n(pour(seen || existsb(fun x=>x)ys)(rev xs++a)(rev zs++b)[][][]o).
Proof. revert ys car seen a b;induction xs as[|x xs IH];intros[|y ys]car seen a b Len;try discriminate.
 - cbn[sumword existsb rev List.app length Nat.mul Nat.add];rewrite orb_false_r;do 2(eapply step with(v:=1);[apply firing;reflexivity|]);constructor.
 - cbn[sumword];destruct(sumword xs ys(RadixRankBits.carry x y car))as[tail d]eqn:R. cbn[length rev existsb];rewrite <-!app_assoc,orb_assoc.
   replace (2*S(length xs)+2)with(S(S(2*length xs+2)))by lia.
   do 2(eapply step with(v:=1);[apply firing;reflexivity|]);specialize(IH ys(RadixRankBits.carry x y car)(seen || y)(x::a)(RadixRankBits.digit x y car::b)ltac:(cbn[length]in Len;lia));rewrite R in IH;exact IH.
Qed.
Lemma sum_step {A:Set} f a n(o:term symbol A):a+n<2^f->
 RAMPortTrace.path positive table(sum false false(digits f a)(digits f n)[][]o)(4*f+4)(4*f+4)
 (ready(0<?n)(digits f a)(digits f(a+n))(digits f(a+n))o).
Proof. intro Fit;pose proof(@accumulate A (digits f a)(digits f n)false false [][]o ltac:(now rewrite !digits_length))as Run;
 rewrite sum_fields,!digits_length,!app_nil_r,nonzero_digit,digits_number in Run by lia;cbn[orb]in Run.
 pose proof(@restore A (rev(digits f a))(rev(digits f(a+n)))(0<?n) [][][]o ltac:(now rewrite !length_rev,!digits_length))as R.
 rewrite !length_rev,!digits_length,!app_nil_r,!rev_involutive in R.
 replace(4*f+4)with((2*f+2)+(2*f+2))by lia;eapply link;[exact Run|exact R]. Qed.
Definition view_start {A:Set} f v pos(o:term symbol A):=equation(rename Sort(RadixScatterNextAtlasStream.view_wire f v))(bus Scan[word(digits f pos);o]).
Fixpoint marked {A:Set} f (rs:list interval):term symbol A:=match rs with []=>z|r::tl=>
 cell(bus(Slice(live r))[word(digits f(lower r));word(digits f(upper r));word(digits f(source r))])(marked f tl)end.
Definition finished {A:Set} f rs(o:term symbol A):=equation(bus Done[marked f rs])o.
Lemma drop_word {A:Set} bs(o:term symbol A):RAMPortTrace.path positive table(equation(word bs)(bus Drop[o]))
 (S(length bs))(S(length bs))(finished 0 [] o).
Proof. induction bs;[apply one,firing;reflexivity|eapply step with(v:=1);[apply firing;reflexivity|exact IHbs]]. Qed.
Theorem scan_view {A:Set} f v :forall pos (o:term symbol A),pos+extent v<2^f->
 let n:=(4*f+8)*length v+f+2 in RAMPortTrace.path positive table(view_start f v pos o)n n(finished f(prefix pos v)o).
Proof. induction v as [|[s len]tl IH];intros pos o Bound.
 - cbn [length prefix];rewrite Nat.mul_0_r,Nat.add_0_l;replace(f+2)with(S(S f))by lia.
   eapply step with(v:=1);[apply firing;reflexivity|]. pose proof(@drop_word A(digits f pos)o)as D;rewrite digits_length in D;exact D.
 - change(pos+(len+extent tl)<2^f)in Bound.
   set(next:=bus After[word(digits f s);rename Sort(RadixScatterNextAtlasStream.view_wire f tl);o]).
   set(span:=Segment pos(pos+len)s). set(saved:=bus Wrap[bus(Slice(0<?len))[word(digits f pos);word(digits f(pos+len));word(digits f s)];o]).
   pose proof(@sum_step A f pos len next ltac:(lia))as Add;specialize(IH(pos+len)saved ltac:(lia)).
   cbn zeta in IH;cbn [length prefix];fold span;replace((4*f+8)*S(length tl)+f+2)with(1+(1+((4*f+4)+(1+((4*f+8)*length tl+f+2+1)))))by lia.
   do 2(eapply step with(v:=1);[apply firing;reflexivity|]). eapply link;[exact Add|].
   eapply step with(v:=1);[apply firing;reflexivity|]. eapply link;[exact IH|]. apply one,firing.
   unfold finished,saved,span;cbn [marked live lower upper source];unfold live;cbn [lower upper];replace(pos<?pos+len)with(0<?len)by(destruct(Nat.ltb_spec 0 len),(Nat.ltb_spec pos(pos+len));try reflexivity;lia);reflexivity.
Qed.
Print Assumptions scan_view.
Print Assumptions signature.

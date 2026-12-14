From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixGatherReads RadixScatterNextResolve RadixScatterNextAtlasStream RadixScatterNextSeams.
From PTSrk.ExplicitPTS.research Require RadixReplyValues RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive flags:Set:=Flags (low_start low_end high_diff:bool).
Definition zero:=Flags false false false.
Definition bump m l h st:=let '(Flags a b c):=st in
 if m:bool then Flags (l || a)(h || b)c else Flags a b(xorb l h || c).
Definition pass st:=let '(Flags a b c):=st in b && (negb a || c).
Fixpoint flags_of(ms xs ys:bytes):flags:=match ms,xs,ys with m::ms,x::xs,y::ys=>bump m x y(flags_of ms xs ys)|_,_,_=>zero end.
Lemma word_flags ms:forall xs ys,length ms=length xs->length ms=length ys->
 flags_of ms xs ys=Flags(existsb(fun b=>b)(masked true ms xs))(existsb(fun b=>b)(masked true ms ys))
 (negb(RadixReplyValues.same_bits(masked false ms xs)(masked false ms ys))).
Proof.
 induction ms as[|m ms IH];intros[|x xs][|y ys]L R;try discriminate;[reflexivity|].
 cbn [length]in L,R;injection L as L;injection R as R;cbn [flags_of];rewrite(IH xs ys L R);clear IH.
 destruct m,x,y;unfold masked,bump;cbn [combine filter map fst snd Bool.eqb existsb orb RadixReplyValues.same_bits xorb andb negb];now rewrite ?Bool.andb_false_l,?Bool.orb_true_l,?Bool.orb_false_l.
Qed.

Inductive command:Set:=Slice(live:bool)|Scan|Inspect|Consume(inner:bool)
 |Read|Left(m:bool)|Right(m l:bool)|EndLeft|EndRight|Back(m l h:bool)
 |Checked(st:flags)|Collect(inner live:bool)|Row(live nominated:bool)|Cons|Done.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:command).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd(Slice _)|Cmd(Checked _)|Cmd(Row _ _)|Cmd Done=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd(Slice _)|Cmd Inspect|Cmd(Consume _)|Cmd EndLeft|Cmd(Collect _ _)=>3
 |Cmd Read|Cmd(Left _)|Cmd(Right _ _)|Cmd(Checked _)|Cmd(Row _ _)=>4
 |Cmd Scan|Cmd EndRight|Cmd Cons|Cmd Done=>2|Cmd(Back _ _ _)=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(Sort RadixPorts.Branch)[head;tail].
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort RadixPorts.Branch,Cmd Scan=>Some(equation(v 1)(bus Inspect[v 0;v 2;v 3]))
 |Sort RadixPorts.EndKey,Cmd Scan=>Some(equation(bus Done[v 0;z])(v 1))
 |Sort RadixPorts.Branch,Cmd Inspect=>Some(equation(v 2)(bus(Consume true)[cell(v 0)(v 1);v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd Inspect=>Some(equation(v 0)(bus(Consume false)[z;v 1;v 2]))
 |Cmd(Slice live),Cmd(Consume inner)=>Some(equation(v 4)(bus Read[v 0;v 1;z;bus(Collect inner live)[v 2;v 3;v 5]]))
 |Sort(RadixPorts.Digit m),Cmd Read=>Some(equation(v 1)(bus(Left m)[v 0;v 2;v 3;v 4]))
 |Sort(RadixPorts.Digit l),Cmd(Left m)=>Some(equation(v 2)(bus(Right m l)[v 1;v 0;v 3;v 4]))
 |Sort(RadixPorts.Digit h),Cmd(Right m l)=>Some(equation(v 1)(bus Read[v 2;v 0;if m then bit false(v 3)else v 3;bus(Back m l h)[v 4]]))
 |Sort RadixPorts.EndKey,Cmd Read=>Some(equation(v 0)(bus EndLeft[v 1;v 2;v 3]))
 |Sort RadixPorts.EndKey,Cmd EndLeft=>Some(equation(v 0)(bus EndRight[v 1;v 2]))
 |Sort RadixPorts.EndKey,Cmd EndRight=>Some(equation(bus(Checked zero)[z;z;z;v 0])(v 1))
 |Cmd(Checked st),Cmd(Back m l h)=>Some(equation(bus(Checked(bump m l h st))[bit m(v 0);bit l(v 1);bit h(v 2);if m then v 3 else bit h(v 3)])(v 4))
 |Cmd(Checked st),Cmd(Collect inner live)=>Some(equation(v 5)(bus Scan[v 0;bus Cons[bus(Row live(inner && pass st))[v 1;v 2;v 4;v 3];v 6]]))
 |Cmd Done,Cmd Cons=>Some(equation(bus Done[v 0;cell(v 2)(v 1)])(v 3))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?5)end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b|f:flags|-_=>destruct f end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 5.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename Sort(@RadixPorts.bits A bs).
Definition initial {A:Set} ms xs ys pad(o:term symbol A):=equation(word ms)(bus Read[word xs;word ys;word pad;o]).
Definition returned {A:Set} st ms xs ys quotient(o:term symbol A):=equation(bus(Checked st)[word ms;word xs;word ys;word quotient])o.
Definition outword ms ys pad:=masked false ms ys++repeat false(count_occ Bool.bool_dec ms true)++pad.
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma zero_stack n pad:repeat false n++false::pad=false::repeat false n++pad.
Proof. induction n;[reflexivity|cbn;congruence]. Qed.
Lemma scan_bits {A:Set} ms:forall xs ys pad(o:term symbol A),length xs=length ms->length ys=length ms->
 line(initial ms xs ys pad o)(4*length ms+3)(returned(flags_of ms xs ys)ms xs ys(outword ms ys pad)o).
Proof.
 induction ms as[|m ms IH];intros[|x xs][|y ys]pad o L R;try discriminate.
 - change(4*length(@nil bool)+3)with 3;do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length]in L,R;injection L as L;injection R as R;cbn [length flags_of].
   replace(4*S(length ms)+3)with (S(S(S((4*length ms+3)+1))))by lia.
   do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   destruct m;[specialize(IH xs ys(false::pad)(bus(Back true x y)[o])L R)|specialize(IH xs ys pad(bus(Back false x y)[o])L R)];
     eapply RadixScatterNextLinearTrace.join;[exact IH| |exact IH|];apply RadixScatterNextLinearTrace.once.
   + unfold returned,outword,masked. cbn [count_occ combine filter map fst snd Bool.eqb repeat Bool.bool_dec List.app].
     rewrite zero_stack. reflexivity.
   + reflexivity.
Qed.
Lemma mask_width k f:k<=f->length(mask k f)=f.
Proof. unfold mask;rewrite length_app,!repeat_length;lia. Qed.
Lemma counted k f:count_occ Bool.bool_dec(mask k f)true=k.
Proof. unfold mask;rewrite count_occ_app;assert(L:forall n,count_occ Bool.bool_dec(repeat true n)true=n)by(induction n;cbn;auto).
 assert(R:forall n,count_occ Bool.bool_dec(repeat false n)true=0)by(induction n;cbn;auto);rewrite L,R;lia. Qed.
Lemma zero_value k:number(repeat false k)=0.
Proof. induction k;cbn [repeat number Nat.b2n];lia. Qed.
Lemma quotient_bits k f hi:k<=f->hi<2^f->outword(mask k f)(digits f hi)[]=digits f(hi/2^k).
Proof. intros K B;unfold outword;rewrite app_nil_r,counted,masked_parts by(rewrite ?digits_length;lia).
 apply binary_injective;[rewrite length_app,repeat_length,length_skipn,!digits_length;lia|].
 rewrite number_app,zero_value,Nat.mul_0_r,Nat.add_0_r,number_drop,!digits_number;auto.
 eapply Nat.le_lt_trans;[apply Nat.Div0.div_le_upper_bound|exact B].
 pose proof(Nat.pow_nonzero 2 k ltac:(lia));nia. Qed.
Definition more {X:Type}(xs:list X):=match xs with []=>false|_=>true end.
Definition chosen k p tl:=@more interval tl && accept(2^k)(lower p)(upper p).
Fixpoint inputs {A:Set} f (rs:list interval):term symbol A:=match rs with []=>z|p::tl=>
 cell(bus(Slice(live p))[word(digits f(lower p));word(digits f(upper p));word(digits f(source p))])(inputs f tl)end.
Fixpoint rows {A:Set} k f (rs:list interval):term symbol A:=match rs with []=>z|p::tl=>
 cell(bus(Row(live p)(chosen k p tl))[word(digits f(lower p));word(digits f(upper p));word(digits f(source p));word(digits f(upper p/2^k))])(rows k f tl)end.
Definition start {A:Set} k f rs(o:term symbol A):=equation(inputs f rs)(bus Scan[word(mask k f);o]).
Definition finish {A:Set} k f rs(o:term symbol A):=equation(bus Done[word(mask k f);rows k f rs])o.
Lemma prefix_bounds f v:forall pos,pos+extent v<2^f->Forall(fun p=>lower p<=upper p /\ upper p<2^f)(prefix pos v).
Proof. induction v as [|[src n]v IH];intros pos B;[constructor|];change(pos+(n+extent v)<2^f)in B;constructor;[cbn;lia|apply IH;lia]. Qed.
Lemma scan_rows {A:Set} k f rs:k<=f->Forall(fun p=>lower p<=upper p /\ upper p<2^f)rs->forall(o:term symbol A),
 line(start k f rs o)((4*f+8)*length rs+1)(finish k f rs o).
Proof. intros K Fit;induction Fit as[|p tl [LH Fit] FT IH];intro o.
 - cbn [length];rewrite Nat.mul_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - set(ms:=mask k f);set(xs:=digits f(lower p));set(ys:=digits f(upper p)).
   set(cont:=bus(Collect(more tl)(live p))[word(digits f(source p));inputs f tl;o]).
   pose proof(@scan_bits A ms xs ys [] cont ltac:(unfold ms,xs;rewrite mask_width,digits_length;lia) ltac:(unfold ms,ys;rewrite mask_width,digits_length;lia))as Bits.
   assert(M:length ms=f)by(apply mask_width;assumption);rewrite M in Bits.
   assert(Q:outword ms ys []=digits f(upper p/2^k))by(apply quotient_bits;assumption).
   rewrite Q in Bits.
   assert(F:pass(flags_of ms xs ys)=accept(2^k)(lower p)(upper p)).
   { rewrite word_flags by(unfold ms,xs,ys;rewrite mask_width,digits_length;lia).
     apply test;assumption. }
   set(saved:=bus Cons[bus(Row(live p)(chosen k p tl))[word xs;word ys;word(digits f(source p));word(digits f(upper p/2^k))];o]).
   specialize(IH saved).
   cbn [length];replace((4*f+8)*S(length tl)+1)with(S(S(S((4*f+3)+S(((4*f+8)*length tl+1)+1)))))by lia.
   do 1(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   eapply RadixScatterNextLinearTrace.fire with(g:=equation(bus(Slice(live p))[word xs;word ys;word(digits f(source p))])(bus(Consume(more tl))[inputs f tl;word ms;o]));[destruct tl;reflexivity|].
   eapply RadixScatterNextLinearTrace.fire with(g:=initial ms xs ys [] cont);[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact Bits|].
   eapply RadixScatterNextLinearTrace.fire with(g:=start k f tl saved).
   + unfold returned,cont,start,saved,chosen;cbn [bus encounter table positive];rewrite F;reflexivity.
   + eapply RadixScatterNextLinearTrace.join;[exact IH|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Fixpoint selected k rs:=match rs with []=>[]|p::tl=>if chosen k p tl then upper p/2^k::selected k tl else selected k tl end.
Lemma selected_pieces k v:forall pos,selected k(prefix pos v)=proposed(2^k)pos(widths v).
Proof. induction v as[|[s n]v IH];intro pos;[reflexivity|]. destruct v as [|[t m]v];[reflexivity|].
 change ((if accept(2^k)pos(pos+n) then (pos+n)/2^k::selected k(prefix(pos+n)((t,m)::v)) else selected k(prefix(pos+n)((t,m)::v)))=proposed(2^k)pos(widths((s,n)::(t,m)::v))).
 rewrite IH;reflexivity. Qed.
Lemma prefix_length v:forall p,length(prefix p v)=length v.
Proof. induction v as[|[s a]v IH];intro p;[reflexivity|cbn [length prefix];now rewrite IH]. Qed.
Theorem view_flags {A:Set} k f v(o:term symbol A):k<=f->extent v<2^f->
 let n:=(4*f+8)*length v+1 in
 RAMPortTrace.path positive table(start k f(prefix 0 v)o)n n(finish k f(prefix 0 v)o) /\
 selected k(prefix 0 v)=crossing_blocks 0(widths v)(2^k).
Proof. intros K V;split;[|rewrite selected_pieces;apply nomination_exact;pose proof(Nat.pow_nonzero 2 k ltac:(lia));lia].
 rewrite <-(prefix_length v 0);apply RadixScatterNextLinearTrace.trace,scan_rows;[assumption|apply prefix_bounds;exact V]. Qed.
Print Assumptions signature.
Print Assumptions view_flags.

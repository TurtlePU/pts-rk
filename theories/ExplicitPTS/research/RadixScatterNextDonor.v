From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixGatherReads RadixScatterNextResolve
 RadixScatterNextMultiPiece RadixScatterNextAffineRows.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixReplyValues RadixGatherPorts RadixScatterNextLinearTrace RadixOperandScalar.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition order (high:Datatypes.comparison)(s c:bool):=match high with Eq=>if Bool.eqb s c then Eq else if s then Gt else Lt|x=>x end.
Definition clip (high:Datatypes.comparison)(s c:bool):=match high with Eq=>s && c|Lt=>s|Gt=>c end.
Lemma compare_digit s c a b:(Nat.b2n s+2*a?=Nat.b2n c+2*b)=order(a?=b)s c.
Proof. unfold order;destruct(Nat.compare_spec a b),s,c;cbn [Nat.b2n Bool.eqb];first[apply Nat.compare_eq_iff;lia|apply Nat.compare_lt_iff;lia|apply Nat.compare_gt_iff;lia]. Qed.
Lemma min_digit s c a b:Nat.min(Nat.b2n s+2*a)(Nat.b2n c+2*b)=Nat.b2n(clip(a?=b)s c)+2*Nat.min a b.
Proof. unfold clip;destruct(Nat.compare_spec a b),s,c;cbn [Nat.b2n andb];lia. Qed.
Inductive cmd:Set:=Clip|Cap(s:bool)|EndCap|Restore(s c:bool)|Clipped(rel:Datatypes.comparison)|StartZip
 |Zip|High(l:bool)|Source(l h:bool)|LastHigh|LastSource|SaveLow(l:bool)|Zipped
 |StartGroup|Group|Put(g:bool)|Groups|StartGlue|Glue|Prepend(l:bool)|Glued|Finish|Donor.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd(Clipped _)|Cmd Zipped|Cmd Groups|Cmd Glued|Cmd Donor=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd Clip|Cmd(Cap _)|Cmd(Clipped _)|Cmd Zipped|Cmd Group|Cmd Glue=>2
 |Cmd StartZip|Cmd Zip|Cmd(High _)|Cmd(Source _ _)|Cmd Finish=>4|Cmd LastHigh|Cmd Groups|Cmd StartGroup|Cmd StartGlue|Cmd Donor=>3
 |Cmd LastSource=>2|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition single {A:Set}(k x:term symbol A):=node(Sort RadixPorts.Single)[k;x].
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort(RadixPorts.Digit s),Cmd Clip=>Some(equation(v 1)(bus(Cap s)[v 0;v 2]))
 |Sort RadixPorts.EndKey,Cmd Clip=>Some(equation(v 0)(bus EndCap[v 1]))
 |Sort(RadixPorts.Digit c),Cmd(Cap s)=>Some(equation(v 1)(bus Clip[v 0;bus(Restore s c)[v 2]]))
 |Sort RadixPorts.EndKey,Cmd EndCap=>Some(equation(bus(Clipped Eq)[z;z])(v 0))
 |Cmd(Clipped rel),Cmd(Restore s c)=>Some(equation(bus(Clipped(order rel s c))[bit c(v 0);bit(clip rel s c)(v 1)])(v 2))
 |Cmd(Clipped _),Cmd StartZip=>Some(equation(v 2)(bus Zip[v 3;v 1;z;bus StartGroup[v 4;v 0;v 5]]))
 |Sort(RadixPorts.Digit l),Cmd Zip=>Some(equation(v 1)(bus(High l)[v 0;v 2;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd Zip=>Some(equation(v 0)(bus LastHigh[v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit h),Cmd(High l)=>Some(equation(v 2)(bus(Source l h)[v 1;v 0;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd LastHigh=>Some(equation(v 0)(bus LastSource[v 1;v 2]))
 |Sort(RadixPorts.Digit s),Cmd(Source l h)=>Some(equation(v 1)(bus Zip[v 2;v 0;bit s(bit h(bit l(v 3)));bus(SaveLow l)[v 4]]))
 |Sort RadixPorts.EndKey,Cmd LastSource=>Some(equation(bus Zipped[z;v 0])(v 1))
 |Cmd Zipped,Cmd(SaveLow l)=>Some(equation(bus Zipped[bit l(v 0);v 1])(v 2))
 |Cmd Zipped,Cmd StartGroup=>Some(equation(v 2)(bus Group[v 1;bus StartGlue[v 0;v 3;v 4]]))
 |Sort(RadixPorts.Digit g),Cmd Group=>Some(equation(v 0)(bus Group[v 1;bus(Put g)[v 2]]))
 |Sort RadixPorts.EndKey,Cmd Group=>Some(equation(bus Groups[z;z;v 0])(v 1))
 |Cmd Groups,Cmd(Put g)=>Some(equation(bus Groups[bit g(v 0);bit g(v 1);bit g(v 2)])(v 3))
 |Cmd Groups,Cmd StartGlue=>Some(equation(v 3)(bus Glue[v 1;bus Finish[v 0;v 4;bit true(bit false(v 2));v 5]]))
 |Sort(RadixPorts.Digit l),Cmd Glue=>Some(equation(v 0)(bus Glue[v 1;bus(Prepend l)[v 2]]))
 |Sort RadixPorts.EndKey,Cmd Glue=>Some(equation(bus Glued[v 0])(v 1))
 |Cmd Glued,Cmd(Prepend l)=>Some(equation(bus Glued[bit l(v 0)])(v 1))
 |Cmd Glued,Cmd Finish=>Some(equation(bus Donor[v 1;v 2;single(bit false(v 0))(v 3)])(v 4))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?6)end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b|k:Datatypes.comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 6.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename Sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma clipping {A:Set} src:forall cap(o:term symbol A),length src=length cap->
 line(equation(word src)(bus Clip[word cap;o]))(3*length src+2)
 (equation(bus(Clipped(number src?=number cap))[word cap;word(digits(length src)(Nat.min(number src)(number cap)))])o).
Proof. induction src as[|s src IH];intros[|c cap]o Len;try discriminate.
 - do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length number];rewrite compare_digit,min_digit;change(Nat.b2n(clip(number src?=number cap)s c)+2*Nat.min(number src)(number cap))with(RadixOperandScalar.bitnum(clip(number src?=number cap)s c)(Nat.min(number src)(number cap))).
   rewrite RadixOperandScalar.digits_bit;replace(3*S(length src)+2)with(S(S((3*length src+2)+1)))by lia.
   do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);eapply RadixScatterNextLinearTrace.join;[apply (IH cap(bus(Restore s c)[o]));cbn[length]in Len;lia|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Fixpoint serial_columns(ls hs ss:bytes):bytes:=match ls,hs,ss with l::ls,h::hs,s::ss=>l::h::s::serial_columns ls hs ss|_,_,_=>[]end.
Definition zipstart {A:Set} ls hs ss acc(o:term symbol A):=equation(word ls)(bus Zip[word hs;word ss;word acc;o]).
Lemma columns {A:Set} ls:forall hs ss acc(o:term symbol A),length ls=length hs->length ls=length ss->
 line(zipstart ls hs ss acc o)(4*length ls+3)(equation(bus Zipped[word ls;word(rev(serial_columns ls hs ss)++acc)])o).
Proof. induction ls as[|l ls IH];intros[|h hs][|s ss]acc o H S;try discriminate.
 - do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length serial_columns rev];rewrite <-!app_assoc. replace(4*Datatypes.S(length ls)+3)with(Datatypes.S(Datatypes.S(Datatypes.S((4*length ls+3)+1))))by lia.
   do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);eapply RadixScatterNextLinearTrace.join;[apply(IH hs ss(s::h::l::acc)(bus(SaveLow l)[o]));cbn[length]in *;lia|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Lemma on_group {A:Set} gs:forall vs(o:term symbol A),line(equation(word gs)(bus Group[word vs;o]))(2*length gs+1)
 (equation(bus Groups[word gs;word gs;word(gs++vs)])o).
Proof. induction gs as[|g gs IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length];replace(2*S(length gs)+1)with(S((2*length gs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH vs(bus(Put g)[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma glue {A:Set} ls:forall gs(o:term symbol A),line(equation(word ls)(bus Glue[word gs;o]))(2*length ls+1)
 (equation(bus Glued[word(ls++gs)])o).
Proof. induction ls as[|l ls IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length];replace(2*S(length ls)+1)with(S((2*length ls+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH gs(bus(Prepend l)[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Definition input {A:Set} f g c d(o:term symbol A):=equation(word(digits f(source d)))(bus Clip[word(digits f c);
 bus StartZip[word(digits f(lower d));word(digits f(upper d));word(digits f g);o]]).
Definition value_bits f c d:=serial_columns(digits f(lower d))(digits f(upper d))(digits f(Nat.min(source d)c)).
Definition pair f g c d:cursor bytes:=(false::digits f(lower d)++digits f g,true::false::digits f g++rev(value_bits f c d)).
Definition receipt {A:Set} bs cap (x:cursor bytes)(o:term symbol A):=equation(bus Donor[word bs;word cap;single(word(fst x))(word(snd x))])o.
Theorem emit {A:Set} f g c d(o:term symbol A):c<2^f->source d<2^f->
 line(input f g c d o)(11*f+11)(receipt(digits f g)(digits f c)(pair f g c d)o).
Proof. intros C S.
 set(ls:=digits f(lower d));set(hs:=digits f(upper d));set(gs:=digits f g);set(cs:=digits f c);set(ss:=digits f(Nat.min(source d)c)).
 set(vs:=rev(serial_columns ls hs ss));set(pay:=@bit A true(bit false(word(gs++vs)))).
 set(close:=bus Finish[word gs;word cs;pay;o]). set(gather:=bus StartGlue[word ls;word cs;o]).
 set(next:=bus StartGroup[word gs;word cs;o]). set(start:=bus StartZip[word ls;word hs;word gs;o]).
 pose proof(@clipping A(digits f(source d))cs start ltac:(unfold cs;now rewrite !digits_length))as ClipIt;unfold cs in ClipIt;rewrite !digits_length,!digits_number in ClipIt by assumption;fold cs ss in ClipIt.
 pose proof(@columns A ls hs ss [] next ltac:(unfold ls,hs;now rewrite !digits_length)ltac:(unfold ls,ss;now rewrite !digits_length))as Z;rewrite app_nil_r in Z;fold vs in Z.
 pose proof(@on_group A gs vs gather)as G;pose proof(@glue A ls gs close)as K.
 assert(L:length ls=f)by(apply digits_length);assert(W:length gs=f)by(apply digits_length);rewrite L in Z,K;rewrite W in G.
 replace(11*f+11)with((3*f+2)+Datatypes.S((4*f+3)+Datatypes.S((2*f+1)+Datatypes.S((2*f+1)+1))))by lia.
 eapply RadixScatterNextLinearTrace.join;[exact ClipIt|]. eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact Z|]. eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact G|]. eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact K|]. apply RadixScatterNextLinearTrace.once;reflexivity. Qed.
Lemma serialized f:forall l h s,serial_columns(digits f l)(digits f h)(digits f s)=RadixScatterNextAffine.interleave(fields f 0 0 0 l h s).
Proof. induction f;intros;[reflexivity|cbn [digits fields serial_columns RadixScatterNextAffine.interleave flat_map snd RadixScatterNextAffine.lo RadixScatterNextAffine.hi RadixScatterNextAffine.src List.app];now rewrite IHf]. Qed.
Lemma packet_bytes f tag g p tail:
 RadixLookup.key(keywidth f)(packet f tag g p tail)=tag::digits f p++digits f g /\
 group_cmp f(packet f tag g p tail)=digits f g.
Proof. unfold RadixLookup.key,group_cmp,comparison,address_bits,packet;cbn [tl firstn].
 set(k:=digits f p++digits f g);assert(L:length k=keywidth f)by(unfold k,keywidth;rewrite length_app,!digits_length;lia).
 rewrite !app_assoc;fold k;rewrite <-L,OccurrenceViews.take_prefix. split;[reflexivity|].
 unfold RadixPaddedGather.fill;rewrite Nat.sub_diag,app_nil_r;unfold k.
 replace f with(length(digits f p))at 1 by apply digits_length;rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity. Qed.
Theorem private_donor f g c d:g<2^f->lower d<2^f->upper d<2^f->c<2^f->
 pair f g c d=RadixGatherPorts.private (keywidth f)(group_cmp f)(RadixScatterNextInputs.tag_field(keywidth f))(column_value f)(seg_write f c g d).
Proof. intros G L H C;unfold RadixGatherPorts.private,RadixReplyRows.encoded,seg_write,pair,value_bits.
 pose proof(@packet_bytes f false g(lower d)(contents f c d))as [K M].
 rewrite K;change(RadixLookup.ask(packet f false g(lower d)(contents f c d)))with false.
 unfold RadixSortedRead.emit,RadixReplyValues.write_raw;cbn [fst snd];rewrite M;unfold column_value.
 destruct(@parsed f false g(lower d)(contents f c d)G L)as[_ [_ T]];rewrite T,triple_contents,serialized by assumption;reflexivity. Qed.
Print Assumptions signature.
Print Assumptions emit.
Print Assumptions private_donor.

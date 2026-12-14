From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixGatherReads RadixScatterNextResolve
 RadixScatterNextMultiPiece RadixScatterNextAffineRows.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixReplyValues RadixGatherPorts RadixScatterNextLinearTrace RadixScatterNextAffinePorts RadixScatterNextAffine RadixScatterNextDonor RadixOpenPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixScatterNextDonor.
Module F:=RadixScatterNextAffinePorts.
Inductive cmd:Set:=Low|Cap(i:bool)|EndCap|Restore(c:bool)|Bottom|StartHigh|High|TopDone|StartFixed
 |ReadPos|ReadEnd(p:bool)|ReadCap(p e:bool)|EndPos|EndEnd|Prepend(p e c:bool)|Fixed|StartGroup|StartGlue|Finish|Done.
Inductive symbol:Set:=Old(a:D.symbol)|Code(k:F.cmd)|Cmd(c:cmd).
Definition sort s:=Old(D.Sort s).
Definition affine s:=match s with F.Sort a=>sort a|F.Cmd c=>Code c end.
Definition positive s:=match s with Old a=>D.positive a|Code k=>F.positive(F.Cmd k)|Cmd Bottom|Cmd TopDone|Cmd Fixed|Cmd Done=>true|_=>false end.
Definition arity s:=match s with Old a=>D.arity a|Code k=>F.aux(F.Cmd k)|Cmd Low|Cmd(Cap _)|Cmd EndPos|Cmd StartGroup|Cmd Fixed=>3
 |Cmd EndCap|Cmd Bottom|Cmd High|Cmd EndEnd=>2|Cmd StartHigh|Cmd StartFixed=>6
 |Cmd ReadPos|Cmd(ReadEnd _)|Cmd(ReadCap _ _)|Cmd StartGlue|Cmd Done=>4|Cmd Finish=>5|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition code {A:Set} c(ws:list(term symbol A)):=node(Code c)ws.
Definition common {A:Set} c(ws:list(term symbol A)):=node(Old(D.Cmd c))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition single {A:Set}(k x:term symbol A):=node(sort RadixPorts.Single)[k;x].
Definition extra(p:symbol)(n:cmd):option(graph symbol nat):= match p,n with
 |Old(D.Sort(RadixPorts.Digit i)),Low=>Some(equation(v 1)(bus(Cap i)[v 0;v 2;v 3]))
 |Old(D.Sort RadixPorts.EndKey),Low=>Some(equation(v 0)(bus EndCap[v 1;v 2]))
 |Old(D.Sort(RadixPorts.Digit c)),Cap i=>Some(equation(v 1)(bus Low[v 0;code(F.Value c i)[v 2];bus(Restore c)[v 3]]))
 |Old(D.Sort RadixPorts.EndKey),EndCap=>Some(equation(bus Bottom[z;v 0])(v 1))
 |Cmd Bottom,Restore c=>Some(equation(bus Bottom[bit c(v 0);v 1])(v 2))
 |Cmd Bottom,StartHigh=>Some(equation(v 2)(bus High[v 1;bus StartFixed[v 3;v 4;v 0;v 5;v 6;v 7]]))
 |Old(D.Sort(RadixPorts.Digit b)),High=>Some(equation(v 0)(bus High[code(F.Top b)[v 1];v 2]))
 |Old(D.Sort RadixPorts.EndKey),High=>Some(equation(bus TopDone[v 0])(v 1))
 |Cmd TopDone,StartFixed=>Some(equation(v 1)(bus ReadPos[v 2;v 3;code F.EndDigits[v 0];bus StartGroup[v 4;v 5;v 6]]))
 |Old(D.Sort(RadixPorts.Digit p)),ReadPos=>Some(equation(v 1)(bus(ReadEnd p)[v 0;v 2;v 3;v 4]))
 |Old(D.Sort RadixPorts.EndKey),ReadPos=>Some(equation(v 0)(bus EndPos[v 1;v 2;v 3]))
 |Old(D.Sort(RadixPorts.Digit e)),ReadEnd p=>Some(equation(v 2)(bus(ReadCap p e)[v 1;v 0;v 3;v 4]))
 |Old(D.Sort RadixPorts.EndKey),EndPos=>Some(equation(v 0)(bus EndEnd[v 1;v 2]))
 |Old(D.Sort(RadixPorts.Digit c)),ReadCap p e=>Some(equation(v 1)(bus ReadPos[v 2;v 0;v 3;bus(Prepend p e c)[v 4]]))
 |Old(D.Sort RadixPorts.EndKey),EndEnd=>Some(equation(bus Fixed[z;z;v 0])(v 1))
 |Cmd Fixed,Prepend p e c=>Some(equation(bus Fixed[bit p(v 0);bit c(v 1);code(F.DigitJob(RadixScatterNextAffine.Fixed p e c))[v 2]])(v 3))
 |Cmd Fixed,StartGroup=>Some(equation(v 3)(common D.Group[v 4;bus StartGlue[v 0;v 1;code F.DirLeaf[v 2];v 5]]))
 |Old(D.Cmd D.Groups),StartGlue=>Some(equation(v 3)(common D.Glue[v 1;bus Finish[v 0;v 4;bit false(bit false(v 2));v 5;v 6]]))
 |Old(D.Cmd D.Glued),Finish=>Some(equation(bus Done[v 1;v 2;single(bit true(v 0))(v 3);v 4])(v 5))
 |_,_=>None end.
Definition table x y:=match y with Cmd n=>extra x n|Old b=>match x with Old a=>option_map(place Old)(D.table a b)|_=>None end|Code _=>None end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?6)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[s|j]|j|j],c;try destruct s;try destruct j;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 6.
Proof. intros x y g E;destruct y as[b|b|c];[destruct x as[a|a|a];try discriminate|discriminate|].
 - assert(H:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old D.positive positive D.arity arity D.table 6 a b g (fun _=>eq_refl)(fun _=>eq_refl)D.signature);exact E).
   change(option_map(place Old)(D.table a b)=Some g)in E;destruct(D.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in H;rewrite regraph_size;destruct(@D.signature _ _ _ R)as(_&_&_&_&_&Size);tauto.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Definition suffix {A:Set} p:term symbol A:=RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.final_program p)).
Fixpoint highs {A:Set} xs(t:term symbol A):=match xs with []=>t|b::tl=>code(F.Top b)[highs tl t]end.
Fixpoint lows {A:Set} (xs:list(bool*bool))(t:term symbol A):=match xs with []=>t|(c,i)::tl=>code(F.Value c i)[lows tl t]end.
Fixpoint fixeds {A:Set} cols(t:term symbol A):=match cols with []=>t|a::tl=>code(F.DigitJob a)[fixeds tl t]end.
Lemma low_app {A:Set} xs ys(t:term symbol A):lows(xs++ys)t=lows xs(lows ys t).
Proof. induction xs as[|[c b]xs IH];cbn;congruence. Qed.
Lemma high_app {A:Set} xs ys(t:term symbol A):highs(xs++ys)t=highs xs(highs ys t).
Proof. induction xs;cbn;congruence. Qed.
Lemma lower {A:Set} ids:forall caps(arg o:term symbol A),length ids=length caps->
 line(equation(word ids)(bus Low[word caps;arg;o]))(3*length ids+2)
 (equation(bus Bottom[word caps;lows(rev(combine caps ids))arg])o).
Proof. induction ids as[|i ids IH];intros[|c caps]arg o E;try discriminate.
 - do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length combine rev];rewrite low_app.
   replace(3*S(length ids)+2)with(S(S((3*length ids+2)+1)))by lia.
   do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);eapply RadixScatterNextLinearTrace.join;[apply (IH caps(code(F.Value c i)[arg])(bus(Restore c)[o]));cbn[length]in E;lia|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Lemma upper {A:Set} bs:forall(arg o:term symbol A),
 line(equation(word bs)(bus High[arg;o]))(S(length bs))(equation(bus TopDone[highs(rev bs)arg])o).
Proof. induction bs;intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [rev length];rewrite high_app;eapply RadixScatterNextLinearTrace.fire;[reflexivity|apply IHbs]. Qed.
Fixpoint specs (ps es cs:bytes):list RadixScatterNextAffine.fixed_bits:=match ps,es,cs with p::ps,e::es,c::cs=>RadixScatterNextAffine.Fixed p e c::specs ps es cs|_,_,_=>[]end.
Lemma fixed {A:Set} ps:forall es cs(arg o:term symbol A),length ps=length es->length ps=length cs->
 line(equation(word ps)(bus ReadPos[word es;word cs;arg;o]))(4*length ps+3)(equation(bus Fixed[word ps;word cs;fixeds(specs ps es cs)arg])o).
Proof. induction ps as[|p ps IH];intros[|e es][|c cs] arg o E C;try discriminate.
 - do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length specs];replace(4*S(length ps)+3)with(S(S(S((4*length ps+3)+1))))by lia.
   do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);eapply RadixScatterNextLinearTrace.join;[apply(IH es cs arg(bus(Prepend p e c)[o]));cbn[length]in *;lia|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma base_word {A:Set} bs:rename Old(@D.word A bs)=word bs.
Proof. unfold D.word;rewrite rename_twice;reflexivity. Qed.
Lemma groups {A:Set} gs vs(o:term symbol A):line(equation(word gs)(common D.Group[word vs;o]))(2*length gs+1)
 (equation(common D.Groups[word gs;word gs;word(gs++vs)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old D.positive positive D.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>o)_ _ _ (@D.on_group unit gs vs(var tt)))as H.
 cbn [graft place sub_graph D.bus rename sub_term map]in H;now rewrite !base_word,!sub_word in H. Qed.
Lemma glued {A:Set} ls gs(o:term symbol A):line(equation(word ls)(common D.Glue[word gs;o]))(2*length ls+1)
 (equation(common D.Glued[word(ls++gs)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old D.positive positive D.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>o)_ _ _ (@D.glue unit ls gs(var tt)))as H.
 cbn [graft place sub_graph D.bus rename sub_term map]in H;now rewrite !base_word,!sub_word in H. Qed.
Lemma reversed_pairs (cs:bytes):forall (ids:bytes),length cs=length ids->rev(combine cs ids)=combine(rev cs)(rev ids).
Proof. induction cs as[|c cs IH];intros[|i ids]E;try discriminate;[reflexivity|].
 cbn [combine rev];rewrite combine_app by(rewrite !length_rev;cbn[length]in E;lia);rewrite IH by(cbn[length]in E;lia);reflexivity. Qed.
Lemma high_text {A:Set} hs p:suffix(F.high_code hs p)=highs hs(@suffix A p).
Proof. induction hs;[reflexivity|change(@code A(F.Top a)[suffix(F.high_code hs p)]=code(F.Top a)[highs hs(suffix p)]);now rewrite IHhs]. Qed.
Lemma low_text {A:Set} ps tag:@suffix A(F.low_code ps tag)=lows ps(code(F.Head tag)[]).
Proof. induction ps as[|[c b]ps IH];[reflexivity|change(@code A(F.Value c b)[suffix(F.low_code ps tag)]=code(F.Value c b)[lows ps(code(F.Head tag)[])]);now rewrite IH]. Qed.
Lemma fixed_text {A:Set} ps fin:RadixReplyTraversal.material(RadixOpenPorts.lit affine(@F.code ps fin))=
 @fixeds A ps(code F.EndDigits[suffix fin]).
Proof. induction ps;[reflexivity|change(@code A(F.DigitJob a)[RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.code ps fin))]=code(F.DigitJob a)[fixeds ps(code F.EndDigits[suffix fin])]);now rewrite IHps]. Qed.
Lemma columns_bits f:forall p e c,specs(digits f p)(digits f e)(digits f c)=map fst(fields f p e c 0 0 0).
Proof. induction f;intros;[reflexivity|cbn[specs fields digits map fst];now rewrite IHf]. Qed.
Definition input {A:Set} f g c p e id blk hs(o:term symbol A):=equation(word(digits f id))(bus Low[word(digits f c);code(F.Head true)[];
 bus StartHigh[word(digits f blk);word(digits f p);word(digits f e);word(digits f g);word hs;o]]).
Definition pair f g p hs:cursor bytes:=(true::digits f p++digits f g,false::false::digits f g++hs).
Definition script_leaf {A:Set}(row:F.row):term symbol A:=RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.directory(Leaf row))).
Definition output {A:Set} f g c xy row(o:term symbol A):=equation(bus Done[word(digits f g);word(digits f c);single(word(fst xy))(word(snd xy));script_leaf row])o.
Theorem emit {A:Set} f g c p e id blk hs(o:term symbol A):
 line(input f g c p e id blk hs o)(12*f+13)(output f g c(pair f g p hs)(component f p e c id blk false 0 0 0)o).
Proof.
 set(ids:=digits f id);set(cs:=digits f c);set(bs:=digits f blk);set(gs:=digits f g);set(ps:=digits f p);set(es:=digits f e).
 set(bottom:=@lows A(rev(combine cs ids))(code(F.Head true)[])).
 set(u:=highs(rev bs)bottom);set(program:=fixeds(specs ps es cs)(code F.EndDigits[u])).
 assert(Prog:code F.DirLeaf[program]=@script_leaf A(component f p e c id blk false 0 0 0)).
 { change(code F.DirLeaf[program]=code F.DirLeaf[RadixReplyTraversal.material(RadixOpenPorts.lit affine(F.code(map fst(fields f p e c 0 0 0))(fallback f c id blk)))]);rewrite fixed_text;unfold fallback,F.script;rewrite high_text,low_text;unfold program,u,bottom,cs,ids,bs,ps,es;rewrite reversed_pairs,columns_bits by(now rewrite !digits_length);reflexivity. }
 set(close:=bus Finish[word gs;word cs;bit false(bit false(word(gs++hs)));code F.DirLeaf[program];o]).
 set(collect:=bus StartGlue[word ps;word cs;code F.DirLeaf[program];o]).
 set(prepare:=bus StartGroup[word gs;word hs;o]).
 set(next:=bus StartFixed[word ps;word es;word cs;word gs;word hs;o]).
 set(start:=bus StartHigh[word bs;word ps;word es;word gs;word hs;o]).
 pose proof(@lower A ids cs(code(F.Head true)[])start ltac:(unfold ids,cs;now rewrite !digits_length))as L.
 pose proof(@upper A bs bottom next)as U. pose proof(@fixed A ps es cs(code F.EndDigits[u])prepare ltac:(unfold ps,es;now rewrite !digits_length)ltac:(unfold ps,cs;now rewrite !digits_length))as Fd.
 pose proof(@groups A gs hs collect)as G. pose proof(@glued A ps gs close)as K.
 assert(I:length ids=f)by(apply digits_length);assert(B:length bs=f)by(apply digits_length);assert(P:length ps=f)by(apply digits_length);assert(W:length gs=f)by(apply digits_length).
 rewrite I in L;rewrite B in U;rewrite P in Fd,K;rewrite W in G.
 replace(12*f+13)with((3*f+2)+S(S f+S((4*f+3)+S((2*f+1)+S((2*f+1)+1)))))by lia.
 eapply RadixScatterNextLinearTrace.join;[exact L|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact U|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact Fd|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact G|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[exact K|];apply RadixScatterNextLinearTrace.once.
 unfold output;rewrite <-Prog;reflexivity.
Qed.
Lemma private_probe f h g p i:g<2^f->p<2^f->
 pair f g p(digits h i)=RadixGatherPorts.private (keywidth f)(group_cmp f)(RadixScatterNextInputs.tag_field(keywidth f))(column_value f)(request f h g p i).
Proof. intros G P;unfold pair,request,RadixGatherPorts.private,RadixReplyRows.encoded.
 destruct(@D.packet_bytes f true g p(digits h i))as[K M];rewrite K.
 change(RadixLookup.ask(packet f true g p(digits h i)))with true;unfold RadixSortedRead.emit,RadixReplyValues.ask_raw;cbn [fst snd];rewrite M.
 destruct(@parsed f true g p(digits h i)G P)as[_ [_ T]];now rewrite T. Qed.
Theorem request_and_directory {A:Set} f h c w i x(o:term symbol A):group x<2^f->offset x<2^f->
 let raw:=request f h(group x)(offset x)i in
 line(input f(group x)c(offset x)(offset x+w)(fallback_id x)(fallback_block x)(digits h i)o)(12*f+13)
 (output f(group x)c(RadixGatherPorts.private(keywidth f)(group_cmp f)(RadixScatterNextInputs.tag_field(keywidth f))(column_value f)raw)(alu_row f c w x None)o).
Proof. intros G P raw;subst raw;rewrite <-private_probe by assumption;apply emit. Qed.
Print Assumptions signature.
Print Assumptions request_and_directory.

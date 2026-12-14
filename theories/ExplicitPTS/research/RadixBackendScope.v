From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia Arith.Wf_nat.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace
 RAMPortGraft RAMPortInjection RAMPortFusion PRAMPortSignature NetNativeRules NetPortNative Framing RAMFrameLanes RecordCodec.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendRows RadixBackendFrameBits RadixBackendWire RadixBackendFrame.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixBackendRecord.
Module Rows:=RadixBackendRows.
Module Bits:=RadixBackendFrameBits.
Module F:=RadixBackendFrame.
Module W:=RadixBackendWire.

(** Scope traverses children in source order. The context and prior-file
    subtrees finish before their declarations can be cited. Binder exits
    restore the previous local depth. *)
From PTSrk.ExplicitPTS.research Require Import RadixBackendScopeOrder.
Inductive scope_class:=Local|Global|NoneBound.
Definition class_of t:=match t with rVar _|eVar _=>Local|rGlobal _|eGlobal _|eUse _=>Global|_=>NoneBound end.
Definition scope_tag (r:F.row):=match load_arg (F.tag_of (fst r))(number(snd r)) with
 |Some t=>t|None=>F.tag_of(fst r) end.
Definition argument_ok g h s (a:list bool):=match class_of(F.tag_of s)with
 |Local=>number a<?h|Global=>number a<?g|NoneBound=>true end.
Fixpoint group (ws:list(list bool)) : list F.row:=match ws with
 |op::a::_::_::xs=>(R.short op,a)::group xs|_=>[] end.
Fixpoint packets(rs:list F.row):list Rows.field:=match rs with []=>[]
 |(op,a)::xs=>Rows.OpField op::Rows.ArgField a::packets xs end.

Lemma which_clean n t :which catalog n=Some t->zero_payload t=t.
Proof.
 unfold which;intro H;apply find_some in H as [I _];cbn [catalog In] in I;
 repeat destruct I as [E|I];try contradiction;subst;reflexivity.
Qed.
Lemma scope_rows op a e r:R.exists_tag(unpack(number op)(number a)(number r))=true->
 Some(scope_tag(R.short op,a))=Framing.code(Cell(unpack(number op)(number a)(number r))(number e)).
Proof.
 unfold scope_tag,F.tag_of,unpack;cbn [fst snd Framing.code];rewrite F.clipped_tag.
 destruct(number r=?0);destruct(which catalog(number op))as [t|]eqn:T;try discriminate.
 rewrite(@which_clean _ _ T);destruct(load_arg t(number a));[reflexivity|discriminate].
Qed.
Lemma lexical_groups ws w:R.rows_ok ws=true->Forall(fun x:list bool=>length x<=w)ws->
 Rows.unfold_scope ws=(Rows.ScopeReserved,packets(group ws)) /\
 map(fun r=>Some(scope_tag r))(group ws)=map Framing.code(records(map number ws))/\
 length(group ws)<=length ws /\ Forall(fun r:F.row=>length(snd r)<=w)(group ws).
Proof.
 induction ws as [ws IH] using (well_founded_induction_type(well_founded_ltof _ (@length(list bool)))).
 rewrite R.raw_lexical,andb_true_iff;intros[A V] Width;destruct ws as [|op [|a [|e [|r xs]]]];try discriminate.
 - repeat split;constructor.
 - cbn [map] in A,V |- *;rewrite R.aligned_four in A;rewrite R.records_four in V |- *.
   cbn [forallb] in V;apply andb_true_iff in V as [Row Valid].
   inversion Width;subst;repeat match goal with F:Forall _ (_::_) |- _=>inversion F;subst;clear F end.
   assert (Lex:R.rows_ok xs=true) by(rewrite R.raw_lexical;now rewrite A,Valid).
   destruct(IH xs ltac:(unfold ltof;cbn [length];lia) Lex ltac:(assumption))as [U [N [Len Wd]]].
   cbn [group packets map length];rewrite N,(@scope_rows op a e r Row).
   unfold Rows.unfold_scope in U |- *;cbn [fold_right];rewrite U;repeat split;auto;try lia;try(now constructor).
Qed.

Inductive control:Set:=Open | Begin | End | Todo(k:command) | Step(s:bool) | Read(s:bool) | EndTag(s:bool)
 | Get(id:R.small)(s:bool) | Skip(s:bool) | After(bound:scope_class)(s:bool)
 | Fresh(bound:scope_class)(s:bool) | LastH(s:bool)|LastOut(s:bool)|Verdict(s:bool)|Finish|Scoped.
Inductive label:Set:=Old(x:F.label)|New(c:control).
Definition nrow s:=Old(F.rf s).
Definition num s:=Old(F.op s).
Definition hd h:=Old(F.hd h).
Definition pos k:=match k with Old s=>F.pos s|New End|New(Todo _)|New(Verdict _)|New Scoped=>true|_=>false end.
Definition aux k:=match k with Old s=>F.aux s|New End|New(Verdict _)=>0
 |New Open|New Begin|New(Todo _)|New Scoped|New(LastOut _)=>1|New Finish|New(LastH _)=>2
 |New(EndTag _)=>3|New(Skip _)=>5|_=>4 end.
Fixpoint program {A:Set} cs(t:RAMPortGraph.term label A):=match cs with
 |[]=>t|k::ks=>node(New(Todo k))[program ks t] end.
Definition read {A:Set} s cs rs g h (o:RAMPortGraph.term label A):=
 equation cs (node(New(Step s))[rs;g;h;o]).
Definition returned {A:Set} b(o:RAMPortGraph.term label A):=equation(node(New(Verdict b))[])o.
Definition bitword {A:Set} bs:=@datum label hd A (fun _=>node(hd E)[]) (stream bs).
Definition source {A:Set} t:=@datum label hd A (fun _=>node(hd E)[])t.
Fixpoint rows {A:Set}(xs:list F.row):RAMPortGraph.term label A:=match xs with []=>node(nrow Rows.Empty)[]
 |(s,a)::rest=>node(nrow(Rows.Tag s))[node(nrow Rows.Payload)[bitword a;rows rest]] end.
Definition tm {A:Set} cs:=@program A cs (node(New End)[]).
Definition machine {A:Set} cs xs g h b(o:RAMPortGraph.term label A):=read b(tm cs)(rows xs)(bitword g)(bitword h)o.
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(F.table a b)
 |Old(F.New F.Valid),New Open=>Some(equation(v 0)(node(nrow(Rows.Scan Rows.ScopeReserved))
       [node(nrow Rows.Empty)[];node(nrow Rows.Finish)[node(New Begin)[v 1]]]))
 |Old(F.Old(Bits.Old(Rows.Old(R.Data E)))),New Open=>Some(equation(node(hd E)[])(v 0))
 |Old(F.Old(Bits.Old(Rows.New Rows.Packed))),New Begin=>Some(read true (node(New(Todo Fetch))[node(New End)[]])
       (v 1)(node(hd E)[])(node(hd E)[])(node(New Finish)[v 0;v 2]))
 |New End,New(Step s)=>Some(equation(v 0)(node(New(EndTag s))[v 1;v 2;v 3]))
 |New(Todo Fetch),New(Step s)=>Some(equation(v 1)(node(New(Read s))[v 0;v 2;v 3;v 4]))
 |New(Todo Under),New(Step s)=>Some(equation(v 3)(node(num Bits.Inc)[node(New(Fresh Local s))[v 0;v 1;v 2;v 4]]))
 |New(Todo Export),New(Step s)=>Some(equation(v 2)(node(num Bits.Inc)[node(New(Fresh Global s))[v 0;v 1;v 3;v 4]]))
 |New(Todo Leave),New(Step s)=>Some(equation(v 3)(node(num Bits.Dec)[node(New(Fresh Local s))[v 0;v 1;v 2;v 4]]))
 |Old(F.Old(Bits.New(Bits.Return _))),New(Fresh Local s)=>Some(read s(v 1)(v 2)(v 3)(v 0)(v 4))
 |Old(F.Old(Bits.New(Bits.Return _))),New(Fresh Global s)=>Some(read s(v 1)(v 2)(v 0)(v 3)(v 4))
 |Old(F.Old(Bits.Old(Rows.New(Rows.Tag id)))),New(Read s)=>Some(equation(v 0)(node(New(Get id s))[v 1;v 2;v 3;v 4]))
 |Old(F.Old(Bits.Old(Rows.New Rows.Payload))),New(Get id s)=>
    let jobs:=program (children(F.tag_of id))(v 2) in
    match class_of(F.tag_of id)with
     |Local=>Some(equation(v 4)(node(num(Bits.GT false))[v 0;node(New(After Local s))[jobs;v 1;v 3;v 5]]))
     |Global=>Some(equation(v 3)(node(num(Bits.GT false))[v 0;node(New(After Global s))[jobs;v 1;v 4;v 5]]))
     |NoneBound=>Some(equation(v 0)(node(Old(F.orig R.Drop))[node(New(Skip s))[jobs;v 1;v 3;v 4;v 5]]))
    end
 |Old(F.Old(Bits.New(Bits.Return b))),New(After Local s)=>Some(read (s && b)(v 1)(v 2)(v 3)(v 0)(v 4))
 |Old(F.Old(Bits.New(Bits.Return b))),New(After Global s)=>Some(read (s && b)(v 1)(v 2)(v 0)(v 3)(v 4))
 |Old(F.Old(Bits.Old(Rows.Old R.Gone))),New(Skip s)=>Some(read s(v 0)(v 1)(v 2)(v 3)(v 4))
 |Old(F.Old(Bits.Old(Rows.New Rows.Empty))),New(EndTag s)=>Some(equation(v 0)(node(Old(F.orig R.Drop))[node(New(LastH s))[v 1;v 2]]))
 |Old(F.Old(Bits.Old(Rows.Old R.Gone))),New(LastH s)=>Some(equation(v 0)(node(Old(F.orig R.Drop))[node(New(LastOut s))[v 1]]))
 |Old(F.Old(Bits.Old(Rows.Old R.Gone))),New(LastOut s)=>Some(returned s (v 0))
 |New(Verdict true),New Finish=>Some(equation(node(New Scoped)[v 0])(v 1))
 |New(Verdict false),New Finish=>Some(equation(v 0)(node(Old(F.orig R.Drop))[node(Old(F.orig R.EmitZero))[v 1]]))
 | _,_=>None end.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?12) end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as [p|p],n as [n|n];try reflexivity.
 all:repeat match goal with
 |x:F.label|-_=>destruct x|x:Bits.label|-_=>destruct x |x:Rows.label|-_=>destruct x |x:R.symbol|-_=>destruct x
 |x:F.control|-_=>destruct x|x:control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:scope_class|-_=>destruct x |x:command|-_=>destruct x |x:head|-_=>destruct x end;try reflexivity.
 all:try match goal with s:R.small |- _=>unfold tested,table;destruct(F.tag_of s);reflexivity end.
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity.
Qed.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(F.table x y).
Proof. destruct x as [[ [x|x]|x]|x];destruct x;try destruct h;reflexivity. Qed.
Theorem signature : rules_well_formed pos aux table 12.
Proof.
 intros p n g T;pose proof(local_rows p n)as H;destruct p as [p|p],n as [n|n].
 { rewrite inherited in T;destruct(F.table p n)as [z|]eqn:R0;try discriminate;inversion T;subst.
   destruct(embedded Old F.pos pos F.aux aux F.table 9 p n z (fun _=>eq_refl)(fun _=>eq_refl)F.signature R0)
     as [P [N [W0 [D [A B]]]]];repeat split;auto;lia. }
 all:cbn [tested] in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
  destruct H as [[[[[P N] F0] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.
Definition emb s:=Old(F.Old s).
Definition erows s:=Old(F.emb_rows s).
Definition eorig s:=Old(F.emb s).
Lemma bits_rows x y:table(emb x)(emb y)=option_map(place emb)(Bits.table x y).
Proof. unfold emb;rewrite inherited,F.inherited;destruct(Bits.table x y);[|reflexivity];cbn [option_map];now rewrite place_twice. Qed.
Lemma row_rules x y:table(erows x)(erows y)=option_map(place erows)(Rows.table x y).
Proof. unfold erows;rewrite inherited,F.inherit_rows;destruct(Rows.table x y);[|reflexivity];cbn [option_map];now rewrite place_twice. Qed.
Lemma orig_rules x y:table(eorig x)(eorig y)=option_map(place eorig)(R.tab x y).
Proof. unfold eorig;rewrite inherited,F.orig_rows;destruct(R.tab x y);[|reflexivity];cbn [option_map];now rewrite place_twice. Qed.
Lemma digit_sub {A B:Set} bs(f:A->RAMPortGraph.term label B):sub_term f(rename emb (@Bits.digits A bs))=bitword bs.
Proof. unfold Bits.digits,bitword;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma old_sub {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename eorig (@R.lit A t))=source t.
Proof. unfold R.lit,source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma increment_word {A:Set} bs(o:RAMPortGraph.term label A):exists d,
 W.path pos table (equation(bitword bs)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[bitword(increment bs)])o)/\d<=2*length bs+1.
Proof.
 destruct(@Bits.carry unit bs(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ emb(fun _:unit=>o) Bits.pos pos Bits.table table(fun _=>eq_refl)bits_rows _ _ _ _ P)as H.
 cbn [graft Bits.ret place rename sub_graph sub_term map] in H;now rewrite !digit_sub in H.
Qed.
Lemma decrement_word {A:Set} bs(o:RAMPortGraph.term label A):exists d,
 W.path pos table (equation(bitword bs)(node(num Bits.Dec)[o]))d d(equation(node(num(Bits.Return true))[bitword(Bits.decrement bs)])o)/\d<=2*length bs+1.
Proof.
 destruct(@Bits.borrow unit bs(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ emb(fun _:unit=>o) Bits.pos pos Bits.table table(fun _=>eq_refl)bits_rows _ _ _ _ P)as H.
 cbn [graft Bits.ret place rename sub_graph sub_term map] in H;now rewrite !digit_sub in H.
Qed.
Lemma compare_word {A:Set} bs arg(o:RAMPortGraph.term label A):exists d,
 W.path pos table (equation(bitword bs)(node(num(Bits.GT false))[bitword arg;o]))d d
 (equation(node(num(Bits.Return(number arg<?number bs)))[bitword bs])o)/\d<=3*length bs+length arg+2.
Proof.
 destruct(@Bits.greater unit bs arg false(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ emb(fun _:unit=>o) Bits.pos pos Bits.table table(fun _=>eq_refl)bits_rows _ _ _ _ P)as H.
 cbn [graft Bits.ret place rename sub_graph sub_term map] in H;now rewrite !digit_sub,Bits.test_gt in H.
Qed.
Lemma erase_word {A:Set} bs(o:RAMPortGraph.term label A):W.path pos table
 (equation(bitword bs)(node(Old(F.orig R.Drop))[o])) (1+length bs) (1+length bs)(equation(node(Old(F.orig R.Gone))[])o).
Proof.
 pose proof(@R.discard_word unit bs (var tt))as P.
 pose proof(@W.transferred _ _ _ _ eorig(fun _:unit=>o) R.pos pos R.tab table(fun _=>eq_refl)orig_rules _ _ _ _ P)as H.
 cbn [graft R.discard R.gone place rename sub_graph sub_term map] in H;now rewrite old_sub in H.
Qed.
Lemma sub_program {A B:Set} (f:A->RAMPortGraph.term label B) ks x:sub_term f(program ks x)=program ks(sub_term f x).
Proof. induction ks;cbn [program sub_term map];rewrite ?IHks;reflexivity. Qed.
Lemma append_program {A:Set} ks cs (x:RAMPortGraph.term label A):program(ks++cs)x=program ks(program cs x).
Proof. induction ks;cbn [program List.app];rewrite ?IHks;reflexivity. Qed.
Definition in_args {A:Set} id arg st rs g h s(o:RAMPortGraph.term label A):=let jobs:=program(children(F.tag_of id))st in
 match class_of(F.tag_of id)with
 |Local=>equation h(node(num(Bits.GT false))[arg;node(New(After Local s))[jobs;rs;g;o]])
 |Global=>equation g(node(num(Bits.GT false))[arg;node(New(After Global s))[jobs;rs;h;o]])
 |NoneBound=>equation arg(node(Old(F.orig R.Drop))[node(New(Skip s))[jobs;rs;g;h;o]])
 end.
Lemma get_hit {A:Set} id s arg st rs g h(o:RAMPortGraph.term label A):
 W.hit pos table(equation(node(nrow Rows.Payload)[arg;rs])(node(New(Get id s))[st;g;h;o])) 1 (in_args id arg st rs g h s o).
Proof. apply W.firing;unfold encounter,in_args;cbn [pos table nrow F.rf F.pos F.emb_rows Bits.pos Rows.positive];destruct(class_of(F.tag_of id));cbn [option_map sub_graph sub_term map];rewrite sub_program;reflexivity. Qed.
Lemma tag_jobs id arg:children(scope_tag(id,arg))=children(F.tag_of id).
Proof. unfold scope_tag;cbn [fst snd];destruct(F.tag_of id);cbn [load_arg];destruct(number arg=?0);reflexivity. Qed.
Lemma tag_check id arg g h:RAMScopeFields.local_check g h(scope_tag(id,arg))=argument_ok g h id arg.
Proof. unfold scope_tag,argument_ok;cbn [fst snd];destruct(F.tag_of id);cbn [load_arg];destruct(number arg=?0);reflexivity. Qed.
Lemma read_scope {A:Set} id arg st rs g h s(o:RAMPortGraph.term label A):exists d,
 W.path pos table (machine(Fetch::st)((id,arg)::rs)g h s o)d d
 (machine(children(scope_tag(id,arg))++st)rs g h (s && RAMScopeFields.local_check(number g)(number h)(scope_tag(id,arg)))o) /\
 d<=3*(length g+length h)+length arg+6.
Proof.
 rewrite tag_jobs,tag_check;unfold machine,tm;rewrite append_program;unfold argument_ok.
 set(jobs:=program (children(F.tag_of id))(program st(node(New End)[])) : RAMPortGraph.term label A).
 assert(P:W.path pos table (read s (program(Fetch::st)(node(New End)[]))(rows((id,arg)::rs))(bitword g)(bitword h)o)
  3 3 (in_args id (bitword arg)(program st(node(New End)[]))(rows rs)(bitword g)(bitword h)s o)).
 { do 2 (eapply W.step with(v:=1);[apply W.firing;reflexivity|]);apply W.one,get_hit. }
 unfold in_args in P;fold jobs in P;destruct(class_of(F.tag_of id))eqn:C.
 - destruct(compare_word h arg (node(New(After Local s))[jobs;rows rs;bitword g;o]))as[d[Run Cost]].
   exists(3+(d+1));split;[eapply W.link;[exact P|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity]|lia].
 - destruct(compare_word g arg (node(New(After Global s))[jobs;rows rs;bitword h;o]))as[d[Run Cost]].
   exists(3+(d+1));split;[eapply W.link;[exact P|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity]|lia].
 - exists(3+((1+length arg)+1));split;[|lia];rewrite andb_true_r;eapply W.link;[exact P|].
   eapply W.link;[apply erase_word|apply W.one,W.firing;reflexivity].
Qed.
Definition adjust cmd g h:=match cmd with Under=>(g,increment h)|Leave=>(g,Bits.decrement h)|Export=>(increment g,h)|_=>(g,h)end.
Lemma adjust_scope {A:Set} cmd st rs g h s(o:RAMPortGraph.term label A):cmd<>Fetch->exists d,
 W.path pos table (machine(cmd::st)rs g h s o)d d (machine st rs(fst(adjust cmd g h))(snd(adjust cmd g h))s o)/\
 d<=2*(length g+length h)+3.
Proof.
 intro C;destruct cmd;[contradiction| | |].
 - destruct(increment_word h (node(New(Fresh Local s))[tm st;rows rs;bitword g;o]))as[d[Run Cost]].
   exists(1+(d+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity]|lia].
 - destruct(decrement_word h (node(New(Fresh Local s))[tm st;rows rs;bitword g;o]))as[d[Run Cost]].
   exists(1+(d+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity]|lia].
 - destruct(increment_word g (node(New(Fresh Global s))[tm st;rows rs;bitword h;o]))as[d[Run Cost]].
   exists(1+(d+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Run|apply W.one,W.firing;reflexivity]|lia].
Qed.
Definition encode_rows rs:=map(fun r=>Some(scope_tag r))rs.
Definition holds w c rs g h:=input c=encode_rows rs /\ number g=globals c /\ number h=locals c /\
 length g<=w /\ length h<=w /\ Forall(fun r:F.row=>length(snd r)<=w)rs.
Lemma command_trace {A:Set} w c z rs g h(o:RAMPortGraph.term label A):one c z->holds w c rs g h->
 S(globals c+locals c)<2^w->exists rs' g' h' d,
 W.path pos table (machine(jobs c)rs g h(valid c)o)d d(machine(jobs z)rs' g' h'(valid z)o)/\
 holds w z rs' g' h' /\ d<=7*w+8 /\ globals z+locals z<=S(globals c+locals c).
Proof.
 intros One;destruct One as [t ks xs gs hs s|ks xs gs hs s|ks xs gs hs s|ks xs gs hs s];
 unfold holds;cbn [input globals locals jobs valid];intros [Eq [G [H [GL [HL Width]]]]] Bound.
 - destruct rs as [|[id a] rs];[discriminate|];inversion Eq;subst t xs;inversion Width as [|? ? AL AW];subst.
   destruct(@read_scope A id a ks rs g h s o)as[d[P C]]. exists rs,g,h,d;split;[exact P|].
   cbn [snd] in AL;repeat split;auto;lia.
 - destruct(@adjust_scope A Under ks rs g h s o ltac:(discriminate)) as[d[P C]]. exists rs,g,(increment h),d;split;[exact P|].
   rewrite increment_value;repeat split;auto;try lia;apply F.increment_fits;lia.
 - destruct(@adjust_scope A Leave ks rs g h s o ltac:(discriminate)) as[d[P C]]. exists rs,g,(Bits.decrement h),d;split;[exact P|].
   rewrite Bits.dec_length,Bits.dec_value by lia;repeat split;auto;lia.
 - destruct(@adjust_scope A Export ks rs g h s o ltac:(discriminate)) as[d[P C]]. exists rs,(increment g),h,d;split;[exact P|].
   rewrite increment_value;repeat split;auto;try lia;apply F.increment_fits;lia.
Qed.
Lemma run_trace {A:Set} w c z n:run c n z->forall rs g h(o:RAMPortGraph.term label A),holds w c rs g h->
 globals c+locals c+n<2^w->exists rs' g' h' d,
 W.path pos table (machine(jobs c)rs g h(valid c)o)d d(machine(jobs z)rs' g' h'(valid z)o)/\
 holds w z rs' g' h' /\ d<=n*(7*w+8).
Proof.
 induction 1 as[c|c m n z One Run IH];intros rs g h o State Bound.
 - exists rs,g,h,0;split;[constructor|split;auto;lia].
 - destruct(@command_trace A w _ _ rs g h o One State ltac:(lia))as[rs1[g1[h1[d1[P[Mid[C1 Growth]]]]]]].
   destruct(IH rs1 g1 h1 o Mid ltac:(lia))as[rs2[g2[h2[d2[Q[Out C2]]]]]].
   exists rs2,g2,h2,(d1+d2);split;[eapply W.link;eassumption|split;auto;cbn [Nat.mul];lia].
Qed.
Lemma finish_scope {A:Set} g h s(o:RAMPortGraph.term label A):exists d,
 W.path pos table(machine [] [] g h s o)d d(returned s o)/\d<=length g+length h+6.
Proof.
 exists(1+(1+((1+length g)+(1+((1+length h)+1)))));split;[|lia].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase_word|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase_word|apply W.one,W.firing;reflexivity].
Qed.
From PTSrk.ExplicitPTS Require Import RecordContents RAMEraseStorage RAMLayout RAMPlacement TreeScopeInput TreeFramed CompactRecords CompactScope RAMCode RAMInput TreeEncoding RAMScopeFields.
Definition root_kind tree:=if tree:bool then claim else library.
Definition scoped tree (xs:list record):=if tree:bool then match RAMCode.parse_words xs with Some _=>true|_=>false end
 else match CompactRecords.parse xs with Some f=>scoped_file f|_=>false end.
Definition accepted tree ws:=F.accepted_frame(root_kind tree)ws && scoped tree(records(map number ws)).
Lemma scope_order tree xs:framed(root_kind tree)xs=true->exists n g h,
 run(Here [Fetch] (map Framing.code xs) 0 0 true)n(Here [] [] g h(scoped tree xs)).
Proof.
 destruct tree;cbn [scoped root_kind];intro Fr.
 - destruct(TreeFramed.framed_claim _ Fr)as[q[Lex Eq]].
   assert(Tags:map Framing.code xs=spell(original q)[]) by(now rewrite Eq,emitted_tags).
   pose proof(@claim_tree q Lex [] [] true)as Ord;destruct Ord as[n Ord].
   exists n,0,(length(forward(declarations q)));unfold parse_words;rewrite Fr,
   (recover_complete _ _ (shape_arity _(proj2(TreeFramed.shaped q))) Tags),Tags.
   change (run (Here [Fetch] (spell(original q)[]) 0 0 true) n (Here [] [] 0 (length(forward(declarations q))) (match word_claim(original q) with Some _=>true|_=>false end)));rewrite claim_checked by assumption;destruct(TreeScopeInput.valid q);exact Ord.
 - destruct(framed_file_total _ Fr)as[f[P [_ Tags]]].
   destruct(@file_tree f (parsed_lexical _ _ P) [] [] true)as[n Ord];exists n,(entries f),0;now rewrite Tags,P.
Qed.
Lemma sub_frame {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename Old (@F.physical_bank A t))=source t.
Proof. unfold F.physical_bank,source;induction t;cbn [PRAMPortData.datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma sub_rowbank {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename erows (@Rows.root A t))=source t.
Proof. unfold Rows.root,source;induction t;cbn [PRAMPortData.datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma sub_packets {A B:Set} rs(f:A->RAMPortGraph.term label B):sub_term f(rename erows (@Rows.fields A(packets rs)))=rows rs.
Proof. induction rs as[|[s a] rs IH];[reflexivity|];cbn [packets Rows.fields rows rename sub_term map];now rewrite IH,sub_rowbank. Qed.
Definition bank {A:Set} tree t(o:RAMPortGraph.term label A):=equation(RAMPortGraph.node(Old(F.orig R.Ready))[source t])
 (RAMPortGraph.node(Old(F.orig R.Check))[RAMPortGraph.node(nrow Rows.Next)[RAMPortGraph.node(Old(F.New(F.Open(root_kind tree))))[RAMPortGraph.node(New Open)[o]]]]).
Definition final {A:Set} b t(o:RAMPortGraph.term label A):=if b:bool then equation(RAMPortGraph.node(New Scoped)[source t])o else equation(RAMPortGraph.node(hd E)[])o.
Lemma after_frame {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w ->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 F.accepted_frame(root_kind tree)ws=true->exists d,W.path pos table
 (equation(RAMPortGraph.node(Old(F.New F.Valid))[source t])(RAMPortGraph.node(New Open)[o]))d d(final(scoped tree(records(map number ws)))t o)/\d<=500*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E Frame.
 assert(Good:R.rows_ok ws=true)by(destruct(R.rows_ok ws)eqn:X;[reflexivity|unfold F.accepted_frame in Frame;rewrite(R.malformed_rejected ws X (root_kind tree))in Frame;discriminate]).
 assert(Le:Forall(fun x:list bool=>length x<=w)ws) by(eapply Forall_impl;[|exact Width];cbn;intros;lia).
 destruct(@lexical_groups ws w Good Le)as[Scan[Names[Count ArgWidth]]];fold q in Count.
 assert(G:Forall R.legal_leaf(words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
   apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 destruct(@Rows.visit_bank unit h t Rg G Rows.ScopeReserved [] (var tt))as[v[Read VisitCost]].
 rewrite E,Rows.input_columns in Read;fold(Rows.unfold_scope ws)in Read;rewrite Scan in Read.
 pose proof(@W.transferred _ _ _ _ erows(fun _:unit=>RAMPortGraph.node(nrow Rows.Finish)[RAMPortGraph.node(New Begin)[o]])
 Rows.positive pos Rows.table table(fun _=>eq_refl)row_rules _ _ _ _ Read)as Visit.
 cbn [Rows.visiting Rows.returned Rows.ret fst snd graft place rename sub_graph sub_term map] in Visit.
 rewrite !sub_rowbank,sub_packets in Visit.
 assert(Prep:W.path pos table (equation(RAMPortGraph.node(Old(F.New F.Valid))[source t])(RAMPortGraph.node(New Open)[o]))(1+(v+2))(1+(v+2))
  (machine[Fetch](group ws)[][]true(RAMPortGraph.node(New Finish)[source t;o]))).
 { eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Visit|].
   eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. }
 unfold F.accepted_frame in Frame;apply andb_true_iff in Frame as [_ Fr].
 destruct(scope_order tree _ Fr)as[n[gs[hs Ord]]].
 pose proof(no_overrun Ord)as Load;unfold load in Load;cbn [jobs input length] in Load;rewrite <-Names,length_map in Load.
 set(b:=scoped tree(records(map number ws)))in *.
 assert(H:holds(w+4)(Here [Fetch](map Framing.code(records(map number ws)))0 0 true)(group ws)[][]).
 { unfold holds,encode_rows;cbn [input globals locals number length];repeat split;try lia;try congruence.
   eapply Forall_impl;[|exact ArgWidth];cbn;intros;lia. }
 assert(Room:0+0+n<2^(w+4))by(rewrite Nat.pow_add_r;change(0+0+n<2^w*16);lia).
 destruct(@run_trace A (w+4) _ _ _ Ord _ _ _ (RAMPortGraph.node(New Finish)[source t;o]) H Room)as[rs[g[hh[d[Run[EndState RunCost]]]]]].
 unfold holds in EndState;cbn [input globals locals] in EndState;destruct EndState as[Empty[_[_[GL[HL _]]]]];destruct rs;[|discriminate].
 cbn [jobs valid] in Run;destruct(@finish_scope A g hh b (RAMPortGraph.node(New Finish)[source t;o]))as[z[Finish Cost]].
 pose proof(R.work_exact Rg)as Visits;rewrite E,R.words_fee in Visits;fold q in Visits.
 pose proof(length_uniform _ ws Width)as Len;fold q in Len;rewrite Len in Visits.
 pose proof(padded_capacity q)as Cap;fold h in Cap.
 pose proof(regular_length _ _ Rg)as Total;rewrite E,length_app,length_map,repeat_length in Total;fold q in Total.
 destruct b.
 - exists((1+(v+2))+(d+(z+1)));split;[eapply W.link;[exact Prep|];eapply W.link;[exact Run|];eapply W.link;[exact Finish|apply W.one,W.firing;reflexivity]|].
   clear -Load Count VisitCost Visits RunCost Cap Total HL GL Cost;nia.
 - pose proof(@F.cleanup unit h t Rg G (var tt)) as Drop.
   pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o) F.pos pos F.table table(fun _=>eq_refl)inherited _ _ _ _ Drop)as Clean.
   cbn [graft place rename sub_graph sub_term map]in Clean;rewrite sub_frame in Clean.
   exists((1+(v+2))+(d+(z+(1+(R.drop_visits t+1)))));split.
   + eapply W.link;[exact Prep|];eapply W.link;[exact Run|];eapply W.link;[exact Finish|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Clean].
   + pose proof(R.discard_cost Rg)as DC;clear -Load Count VisitCost Visits RunCost Cap Total HL GL Cost DC;nia.
Qed.
Theorem connected_scope {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w ->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists d,W.path pos table(bank tree t o)d d(final(accepted tree ws)t o)/\d<=621*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@F.connected_frame unit (root_kind tree) w ws t (var tt) Q Width Rg E)as[a[P Charge]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>RAMPortGraph.node(New Open)[o])F.pos pos F.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Frame.
 cbn [F.bank graft place rename sub_graph sub_term map] in Frame;rewrite sub_frame in Frame;fold(bank tree t o)in Frame.
 unfold accepted;fold q in Charge;destruct(F.accepted_frame(root_kind tree)ws)eqn:Good;cbn [F.final graft place rename sub_graph sub_term map andb]in Frame|-*.
 - rewrite sub_frame in Frame;destruct(@after_frame A tree w ws t o Q Width Rg E Good)as[b[P2 Bound]];fold q in Bound.
   exists(a+b);split;[eapply W.link;eassumption|nia].
 - exists(a+1);split;[eapply W.link;[exact Frame|apply W.one,W.firing;reflexivity]|nia].
Qed.
From PTSrk.ExplicitPTS Require Import NetFrontPorts.
From PTSrk.ExplicitPTS.research Require RadixFront.
Inductive host:Set:=Core(s:label)|Word(s:NetWords.control)|Reader(s:NetBits.state)|Failure|Start(k:bool).
Definition host_data h:=Core(hd h).
Definition read_head s:=match s with Old x=>F.read_head x|_=>None end.
Definition split_ready s:=match s with Old x=>F.split_ready x|_=>false end.
Definition positive s:=match s with Core k=>pos k|Failure=>true|_=>false end.
Definition arity s:=match s with Core k=>aux k|Word k=>S (NetWords.aux k)|Reader k=>S(NetBits.argc k)|Failure=>0|Start _=>1 end.
Definition launcher {A:Set} k (t o:RAMPortGraph.term host A):=equation(RAMPortGraph.node(Core(Old(F.orig R.Ready)))[t])
  (RAMPortGraph.node(Core(Old(F.orig R.Check)))[RAMPortGraph.node(Core(nrow Rows.Next))[RAMPortGraph.node(Core(Old(F.New(F.Open(root_kind k)))))[RAMPortGraph.node(Core(New Open))[o]]]]).
Definition rules c p n:=match n,p with
 |Core y,Core x=>option_map(place Core)(table x y)
 |Word k,Core x=>match read_head x with Some h=>wrow host_data Word (Core(Old(F.orig R.Ready))) h k|_=>None end
 |Reader k,Core x=>match read_head x with Some h=>brow host_data Word Reader (Core(Old(F.orig R.Ready))) Failure c h k|_=>None end
 |Start k,Core x=>if split_ready x then Some(launcher k (var 0)(var 1))else None
 |Start _,Failure=>Some(equation(RAMPortGraph.node(host_data E)[])(var 0))
 |_,_=>None end.
Definition input c k bs:=RadixFront.input host_data Word Reader (Core(Old(F.orig R.Ready))) Failure (Start k)c bs.
Definition port_result b t:=place Core(final b t (var tt)).
Lemma renamed_bank t:NetWords.wires t=[]->@rename _ _ Core unit(source t)=RadixFront.literal host_data t.
Proof.
 unfold source,RadixFront.literal;induction t;intro W0;cbn [NetWords.wires] in W0;try discriminate;
   repeat match goal with H:_++_=[] |- _=>apply app_eq_nil in H as [? ?] end;
   cbn [PRAMPortData.datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3 by assumption;reflexivity.
Qed.
Lemma host_path {A:Set} c (g h:graph label A) d v:W.path pos table g d v h->
 RAMPortTrace.path positive (rules c)(place Core g)d v (place Core h).
Proof. intro Run;apply W.physical in Run;induction Run;[apply RAMPortTrace.idle|].
 eapply RAMPortTrace.step;[|exact IHRun];eapply (disjoint_round Core pos positive table(rules c));try exact H;intros;reflexivity. Qed.
Theorem serial_scoping c k ws:0<c->Forall(fun x:list bool=>length x=width c(length ws))ws->
 exists t d,RAMPortTrace.path positive (rules c)(input c k(concat ws))d d(port_result (accepted k ws)t) /\
 NetWords.words t=map stream ws++repeat Blank (2^Nat.log2_up(length ws)-length ws) /\ d<=(3100+625*c)*(length(concat ws)+1).
Proof.
 intros C Width;destruct(serial_bit_bank c ws C Width)as [r[t[Front[Rg[E B]]]]].
 set(q:=length ws)in *;set(w:=width c q)in *.
 assert(Q:q<2^w).
 { pose proof(ex_bound q)as [_ U];unfold w,width;assert(exponent q<=c*exponent q)by nia.
   eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia. }
 destruct(@connected_scope unit k w ws t (var tt) Q Width Rg E)as [d [Run Charge]];fold q in Charge.
 assert (Good:Forall R.legal_leaf (words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
    apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 assert (Launch:RAMPortTrace.path positive (rules c)
   (RadixFront.state host_data Word Reader (Core(Old(F.orig R.Ready))) Failure (Start k)(Pack(Answer t))) 1 1 (place Core(bank k t(var tt)))).
 { apply RAMPortTrace.one,firing;unfold RadixFront.state,RadixFront.entry,bank;cbn [bit_frame word_frame body map List.app place rename].
   rewrite renamed_bank by (eapply R.no_wires;eassumption);reflexivity. }
 exists t,(r+(1+d));split.
 - eapply RAMPortTrace.link;[|eapply RAMPortTrace.link;[exact Launch|]].
   + exact (@RadixFront.prefix_path host host_data Word Reader (Core(Old(F.orig R.Ready))) Failure (Start k) positive
      (rules c)c arity eq_refl eq_refl (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)
      (fun _ _=>eq_refl)(fun _ _=>eq_refl) _ _ _ Front).
   + now apply host_path.
 - split;[exact E|];pose proof(length_uniform _ ws Width)as Len;fold q w in Len.
   assert (Wpos:0<w) by (unfold w,width;pose proof(exponent_pos q);nia).
   set(n:=length(concat ws)) in *;destruct q as [|q0] eqn:N.
   + assert(w=c)by(unfold w,width,exponent;change(c*1=c);lia);clear -Charge Len B H;cbn [Nat.mul] in Len;subst n;nia.
   + assert (SQ:S q0<=n) by nia. assert(SW:w<=n) by nia.
     clear -Charge Len B SQ SW;nia.
Qed.
Lemma known_data x h:read_head x=Some h->x=hd h.
Proof. destruct x as [x|x];try discriminate;intro E;cbn [read_head] in E;now rewrite(F.known_data x E). Qed.
Lemma known_ready x:split_ready x=true->x=Old(F.orig R.Ready).
Proof. destruct x as [x|x];try discriminate;intro E;cbn [split_ready] in E;now rewrite(@F.known_ready x E). Qed.
Theorem host_signature c:rules_well_formed positive arity (rules c)(12+c).
Proof.
 intros p n rhs T;destruct n as [y|k|b| |k],p as [x|ww|bb| |kk];try discriminate.
 - cbn [rules] in T;destruct(table x y)as[g|]eqn:R0;try discriminate;inversion T;subst.
   destruct(embedded Core pos positive aux arity table 12 x y g (fun _=>eq_refl)(fun _=>eq_refl) signature R0)
     as [P [N [W0 [D [A B]]]]];repeat split;auto;lia.
 - cbn [rules] in T;destruct(read_head x)as[h|]eqn:H;try discriminate;rewrite(known_data x H).
   destruct (@valid_word host host_data Word (Core(Old(F.orig R.Ready))) Failure arity (fun _=>eq_refl)
     (fun _=>ltac:(cbn;lia)) eq_refl eq_refl h k rhs T) as [W0 [D [A B]]];repeat split;auto;lia.
 - cbn [rules] in T;destruct(read_head x)as[h|]eqn:H;try discriminate;rewrite(known_data x H).
   destruct (@valid_bit host host_data Word Reader (Core(Old(F.orig R.Ready))) Failure arity (fun _=>eq_refl)
     (fun _=>ltac:(cbn;lia))(fun _=>ltac:(cbn;lia)) eq_refl eq_refl c h b rhs T) as [W0 [D [A B]]];repeat split;auto;lia.
 - cbn [rules] in T;destruct(split_ready x)eqn:H;try discriminate;rewrite(@known_ready x H);inversion T;subst.
   repeat split;try reflexivity;cbn;lia.
 - inversion T;subst;repeat split;try reflexivity;cbn;lia.
Qed.
Definition project s:=match s with Core x=>read_head x|_=>None end.
Corollary serial_reject c k ws:0<c->Forall(fun x:list bool=>length x=width c(length ws))ws->accepted k ws=false->
 exists d,RAMPortTrace.path positive (rules c)(input c k (concat ws))d d(RadixFront.result host_data []) /\
 RadixFront.observe project(RadixFront.result host_data [])=Some [] /\d<=(3100+625*c)*(length(concat ws)+1).
Proof. intros C W0 Bad;destruct(@serial_scoping c k ws C W0)as[t[d[P[_ Cost]]]];rewrite Bad in P;exists d;auto. Qed.
Theorem impossible_length c k bs:0<c->(forall q,length bs<>Serial.bits c q)->
 exists d,RAMPortTrace.path positive(rules c)(input c k bs)d d(RadixFront.result host_data []) /\
 RadixFront.observe project(RadixFront.result host_data [])=Some [] /\ d<=(31+4*c)*(length bs+2).
Proof.
 exact (@RadixFront.impossible_length host host_data Word Reader (Core(Old(F.orig R.Ready))) Failure (Start k) positive (rules c)c
   arity eq_refl eq_refl (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)
   (fun _ _=>eq_refl)(fun _ _=>eq_refl)eq_refl eq_refl eq_refl project(fun _=>eq_refl)bs).
Qed.
Definition controls:=R.both(fun b=>map(fun s=>Get s b)R.smalls)++[Open;Begin;End;Finish;Scoped]++map Todo[Fetch;Under;Leave;Export]++
 R.both(fun b=>[Step b;Read b;EndTag b;Skip b;After Local b;After Global b;After NoneBound b;
  Fresh Local b;Fresh Global b;Fresh NoneBound b;LastH b;LastOut b;Verdict b]).
Lemma finite_controls s:In s controls.
Proof.
 unfold controls;repeat rewrite in_app_iff;destruct s.
 all:try solve[left;apply(@R.pick control (fun b=>map(fun x=>Get x b)R.smalls) s);apply in_map_iff;exists id;auto using R.all_small].
 all:right;try solve[left;cbn;tauto].
 all:right;try solve[left;apply in_map;destruct k;cbn;tauto].
 all:right;apply(@R.pick control (fun b=>[Step b;Read b;EndTag b;Skip b;After Local b;After Global b;After NoneBound b;
  Fresh Local b;Fresh Global b;Fresh NoneBound b;LastH b;LastOut b;Verdict b]) s);try destruct bound;cbn;tauto.
Qed.
Definition labels:=map Core (map Old F.frame_labels++map New controls)++[Start false;Start true;Failure]++
 map Word [Wrap;Restore;Level;Second;Gather;Odd;Twin;Return]++ map Reader [Boundary;Remaining;Grow;NetBits.Extra;ReadExtra;Width;ReadWidth;DropN;DropR;
   Discard;More;Group;Marks;ReadGroup;DropMarks].
Theorem finite_host s:In s labels.
Proof.
 unfold labels;repeat rewrite in_app_iff;destruct s as [[x|x]|w|b| |mode].
 - left;apply in_map,in_or_app;left;apply in_map,F.finite_frame.
 - left;apply in_map,in_or_app;right;apply in_map,finite_controls.
 - right;right;left;apply in_map;destruct w;cbn;tauto.
 - right;right;right;apply in_map;destruct b;cbn;tauto.
 - right;left;cbn;tauto.
 - right;left;destruct mode;cbn;tauto.
Qed.
Theorem tree_scope_exact ws:accepted true ws=true<->aligned(map number ws)=true /\
 exists q,RAMScope.represents (records(map number ws))q.
Proof.
 unfold accepted,F.accepted_frame,scoped,root_kind;rewrite !andb_true_iff,parse_words_exact.
 set(xs:=records(map number ws));destruct(RAMScope.decode xs)as[q|]eqn:Dec;cbn [option_map].
 - pose proof(proj1(RAMScope.decode_exact xs q) Dec)as Rep;assert(Fr:framed claim xs=true).
   { apply framing_exact;exact(proj1 Rep). } rewrite Fr;firstorder.
 - split;[intuition discriminate|intros[_ [q Rep]];apply RAMScope.decode_exact in Rep;congruence].
Qed.
Theorem file_scope_exact ws:accepted false ws=true<->aligned(map number ws)=true /\
 exists f,CompactRecords.represents(records(map number ws))f /\ scoped_file f=true.
Proof.
 unfold accepted,F.accepted_frame,scoped,root_kind;rewrite !andb_true_iff;set(xs:=records(map number ws));split.
 - intros[[A Fr] Sc];destruct(framed_file_total _ Fr)as[f[P Rep]];rewrite P in Sc;eauto.
 - intros[A[f[Rep Sc]]];assert(Fr:framed library xs=true)by(apply framing_exact;exact(proj1 Rep)).
   assert(P:CompactRecords.parse xs=Some f)by(unfold CompactRecords.parse;rewrite (proj2 Rep),(read_library _ Sc);reflexivity);now rewrite Fr,P.
Qed.
Print Assumptions tree_scope_exact.
Print Assumptions file_scope_exact.
Print Assumptions after_frame.
Print Assumptions connected_scope.
Print Assumptions serial_scoping.
Print Assumptions host_signature.
Print Assumptions serial_reject.
Print Assumptions impossible_length.
Print Assumptions finite_host.

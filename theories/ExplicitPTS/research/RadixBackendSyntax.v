From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia Arith.Wf_nat.
From PTSrk.ExplicitPTS Require Import RAMFrameLanes RecordCodec Framing RAMInput CompactRecords NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace
 RAMPortGraft RAMPortInjection RAMPortFusion PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendRows RadixBackendFrame RadixBackendScope RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixBackendRecord.
Module Rows:=RadixBackendRows.
Module F:=RadixBackendFrame.
Module S:=RadixBackendScope.
Module W:=RadixBackendWire.

(** The reader carries a continuation for every unfinished prefix constructor.
    Returning a child either starts the next one or closes its parent. All
    payload bits belong to the result and retain their original encoding. *)
Inductive degree:=Zero|One|Two|Three|Four.
Definition width d:=match d with Zero=>0|One=>1|Two=>2|Three=>3|Four=>4 end.
Definition degree_of t:=match snd(layout t) with []=>Zero|[_]=>One|[_;_]=>Two|[_;_;_]=>Three|_=>Four end.
Definition shape s:=degree_of(F.tag_of s).
Lemma shape_arg s a:degree_of(S.scope_tag(s,a))=shape s.
Proof. unfold S.scope_tag,shape;cbn [fst snd];destruct(F.tag_of s);cbn [load_arg];destruct(number a=?0);reflexivity. Qed.
Lemma count_degree t:width(degree_of t)=length(snd(layout t)).
Proof. destruct t;reflexivity. Qed.
Inductive control:Set:=Open|Begin|Next|Get(s:R.small)|Built|Wait1(s:R.small)|Wait2(s:R.small)|Wait3(s:R.small)|Wait4(s:R.small)
 |Syntax(s:R.small)(d:degree)|Finish|Last|Parsed.
Inductive label:Set:=Old(s:S.label)|New(c:control).
Definition hd h:=Old(S.hd h).
Definition row s:=Old(S.nrow s).
Definition pos k:=match k with Old s=>S.pos s|New Built|New(Syntax _ _)|New Parsed=>true|_=>false end.
Definition aux k:=match k with Old s=>S.aux s|New Open|New Begin|New Next|New(Get _)=>1|New(Syntax _ d)=>S(width d)
 |New(Wait2 _)|New Last=>3|New(Wait3 _)=>4|New(Wait4 _)=>5|_=>2 end.
Definition source {A:Set} t:=@datum label hd A (fun _=>node(hd E)[])t.
Definition word {A:Set} a:=@source A(stream a).
Fixpoint rows {A:Set}(xs:list F.row):RAMPortGraph.term label A:=match xs with []=>node(row Rows.Empty)[]
 |(s,a)::rest=>node(row(Rows.Tag s))[node(row Rows.Payload)[word a;rows rest]]end.
Definition parse {A:Set}(rs o:RAMPortGraph.term label A):=equation rs(node(New Next)[o]).
Definition built {A:Set}(tree rs o:RAMPortGraph.term label A):=equation(node(New Built)[tree;rs])o.
Definition start {A:Set} s(arg rs o:RAMPortGraph.term label A):=match shape s with
 |Zero=>built(node(New(Syntax s Zero))[arg])rs o
 |_=>parse rs(node(New(Wait1 s))[arg;o])end.
Definition first {A:Set} s(a rs arg o:RAMPortGraph.term label A):=match shape s with
 |One=>built(node(New(Syntax s One))[arg;a])rs o|_=>parse rs(node(New(Wait2 s))[arg;a;o])end.
Definition second {A:Set} s(b rs arg a o:RAMPortGraph.term label A):=match shape s with
 |Two=>built(node(New(Syntax s Two))[arg;a;b])rs o|_=>parse rs(node(New(Wait3 s))[arg;a;b;o])end.
Definition third {A:Set} s(c rs arg a b o:RAMPortGraph.term label A):=match shape s with
 |Three=>built(node(New(Syntax s Three))[arg;a;b;c])rs o|_=>parse rs(node(New(Wait4 s))[arg;a;b;c;o])end.
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(S.table a b)
 |Old(S.New S.Scoped),New Open=>Some(equation(v 0)(node(row(Rows.Scan Rows.ScopeReserved))
  [node(row Rows.Empty)[];node(row Rows.Finish)[node(New Begin)[v 1]]]))
 |Old(S.Old(F.Old(F.Bits.Old(Rows.Old(R.Data E))))),New Open=>Some(equation(node(hd E)[])(v 0))
 |Old(S.Old(F.Old(F.Bits.Old(Rows.New Rows.Packed)))),New Begin=>Some(parse(v 1)(node(New Finish)[v 0;v 2]))
 |Old(S.Old(F.Old(F.Bits.Old(Rows.New(Rows.Tag s))))),New Next=>Some(equation(v 0)(node(New(Get s))[v 1]))
 |Old(S.Old(F.Old(F.Bits.Old(Rows.New Rows.Payload)))),New(Get s)=>Some(start s(v 0)(v 1)(v 2))
 |New Built,New(Wait1 s)=>Some(first s(v 0)(v 1)(v 2)(v 3))
 |New Built,New(Wait2 s)=>Some(second s(v 0)(v 1)(v 2)(v 3)(v 4))
 |New Built,New(Wait3 s)=>Some(third s(v 0)(v 1)(v 2)(v 3)(v 4)(v 5))
 |New Built,New(Wait4 s)=>Some(built(node(New(Syntax s Four))[v 2;v 3;v 4;v 5;v 0])(v 1)(v 6))
 |New Built,New Finish=>Some(equation(v 1)(node(New Last)[v 0;v 2;v 3]))
 |Old(S.Old(F.Old(F.Bits.Old(Rows.New Rows.Empty)))),New Last=>Some(equation(node(New Parsed)[v 0;v 1])(v 2))
 |_,_=>None end.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(S.table x y).
Proof. destruct x as [[[[x|x]|x]|x]|x];destruct x;try destruct h;reflexivity. Qed.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?8) end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as [p|p],n as [n|n];try reflexivity.
 all:repeat match goal with
 |x:S.label|-_=>destruct x|x:F.label|-_=>destruct x|x:F.Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x
 |x:R.symbol|-_=>destruct x|x:S.control|-_=>destruct x|x:F.control|-_=>destruct x|x:F.Bits.op|-_=>destruct x
 |x:Rows.local|-_=>destruct x|x:head|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
 all:unfold tested,table,start,first,second,third;repeat match goal with |-context[shape ?s]=>destruct(shape s) end;reflexivity.
Qed.
Theorem signature : rules_well_formed pos aux table 12.
Proof.
 intros p n g T;pose proof(local_rows p n)as H;destruct p as [p|p],n as [n|n].
 { rewrite inherited in T;destruct(S.table p n)as[z|]eqn:R0;try discriminate;inversion T;subst.
   apply (embedded Old S.pos pos S.aux aux S.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)S.signature R0). }
 all:cbn [tested] in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P N] F0] B] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Definition make {A:Set} s a d(kids:list(RAMPortGraph.term label A)):=node(New(Syntax s d))(word a::kids).
Inductive represents {A:Set}:RAMPortGraph.term label A->RAMInput.node->Prop:=
 |atom s v:represents(make s v Zero [])(RAMInput.leaf(S.scope_tag(s,v)))
 |one s v a x:represents a x->represents(make s v One [a])(RAMInput.unary(S.scope_tag(s,v))x)
 |two s v a x b y:represents a x->represents b y->represents(make s v Two [a;b])(RAMInput.binary(S.scope_tag(s,v))x y)
 |three s v a x b y c z:represents a x->represents b y->represents c z->represents(make s v Three [a;b;c])(RAMInput.ternary(S.scope_tag(s,v))x y z)
 |four s v a x b y c z e u:represents a x->represents b y->represents c z->represents e u->represents(make s v Four [a;b;c;e])(RAMInput.quaternary(S.scope_tag(s,v))x y z u).
Definition handles {A:Set} x:=forall rs suffix, S.encode_rows rs=spell x suffix ->
 exists fs (tree:RAMPortGraph.term label A),S.encode_rows fs=suffix /\ represents tree x /\
 forall o,exists d,W.path pos table(parse(rows rs)o)d d(built tree(rows fs)o)/\d<=6*CompactRecords.nodes x.
Fixpoint sized_tree {A:Set} w(t:RAMPortGraph.term label A):bool:=match t with
 |node(New(Syntax _ _))(a::kids)=>(agents a=?S w)&&forallb(sized_tree w)kids|_=>false end.
Definition width_ok {A:Set} w(t:RAMPortGraph.term label A):=sized_tree w t=true.
Lemma word_agents {A:Set} v:agents(@word A v)=S(length v).
Proof. unfold word,source;induction v;cbn [stream datum agents map fold_right length];lia. Qed.
Lemma width_make {A:Set} w s v d (kids:list(RAMPortGraph.term label A)):width_ok w(make s v d kids)<->length v=w /\Forall(width_ok w)kids.
Proof. unfold width_ok,make;cbn[sized_tree];rewrite andb_true_iff,Nat.eqb_eq,word_agents,forallb_forall,Forall_forall;intuition congruence. Qed.
Lemma storage_exact {A:Set} pt x:represents pt x->forall w,width_ok w pt->agents(pt:RAMPortGraph.term label A)=(w+2)*CompactRecords.nodes x.
Proof. induction 1;intros w Bound;apply width_make in Bound as[L Kids];repeat match goal with H:Forall _ (_::_)|-_=>inversion H;subst;clear H end;
  repeat match goal with H:forall _ ,width_ok _ ?p->_ ,W:width_ok ?w ?p|-_=>specialize(H w W) end;
  unfold make;cbn[agents map fold_right CompactRecords.nodes];rewrite word_agents;nia. Qed.
Definition row_width w(r:F.row):=length(snd r)=w.
Definition handles_width {A:Set} x:=forall rs suffix, S.encode_rows rs=spell x suffix ->
 exists fs (tree:RAMPortGraph.term label A),S.encode_rows fs=suffix /\ represents tree x /\
 (forall w,Forall(row_width w)rs->width_ok w tree /\Forall(row_width w)fs) /\
 forall o,exists d,W.path pos table(parse(rows rs)o)d d(built tree(rows fs)o)/\d<=6*CompactRecords.nodes x.
Lemma entering {A:Set} s a fs(o:RAMPortGraph.term label A):W.path pos table(parse(rows((s,a)::fs))o)2 2(start s(word a)(rows fs)o).
Proof. eapply W.step with(v:=1)(u:=equation(node(row Rows.Payload)[word a;rows fs])(node(New(Get s))[o]));[apply W.firing;reflexivity|];apply W.one,W.firing;unfold encounter;
 cbn [pos table row S.nrow F.rf S.pos F.pos F.Bits.pos Rows.positive];unfold start;destruct(shape s);reflexivity. Qed.
Lemma child1 {A:Set} s(a rs arg o:RAMPortGraph.term label A):W.hit pos table(built a rs (node(New(Wait1 s))[arg;o]))1(first s a rs arg o).
Proof. apply W.firing;unfold encounter;cbn [pos table row S.nrow F.rf S.pos F.pos F.Bits.pos Rows.positive];unfold first;destruct(shape s);reflexivity. Qed.
Lemma child2 {A:Set} s(b rs arg a o:RAMPortGraph.term label A):W.hit pos table(built b rs (node(New(Wait2 s))[arg;a;o]))1(second s b rs arg a o).
Proof. apply W.firing;unfold encounter;cbn [pos table row S.nrow F.rf S.pos F.pos F.Bits.pos Rows.positive];unfold second;destruct(shape s);reflexivity. Qed.
Lemma child3 {A:Set} s(c rs arg a b o:RAMPortGraph.term label A):W.hit pos table(built c rs (node(New(Wait3 s))[arg;a;b;o]))1(third s c rs arg a b o).
Proof. apply W.firing;unfold encounter;cbn [pos table row S.nrow F.rf S.pos F.pos F.Bits.pos Rows.positive];unfold third;destruct(shape s);reflexivity. Qed.
Lemma degree_exact s a d: length(snd(layout(S.scope_tag(s,a))))=width d->shape s=d.
Proof. rewrite <-count_degree,shape_arg;destruct(shape s),d;cbn [width];congruence. Qed.
Theorem parse_tree_width {A:Set} x:RAMInput.arities x->@handles_width A x.
Proof.
 induction x as[t|t a Ia|t a Ia b Ib|t a Ia b Ib c Ic|t a Ia b Ib c Ic e Ie];cbn [RAMInput.arities];intros Ar [|[s v] rs] suffix Names;try discriminate;inversion Names as[[Tag Tail]];subst t.
 - rename Ar into Count.
   assert(D:shape s=Zero)by(apply (@degree_exact s v Zero);exact Count).
   exists rs,(make s v Zero []);split;[congruence|split;[constructor;assumption|split]].
   { intros w All;inversion All as[|? ? V Ws];subst;unfold row_width in V;cbn[snd]in V.
     split;[apply width_make;split;[assumption|repeat constructor;assumption]|exact Ws]. }
   intro o.
   pose proof(@entering A s v rs o)as Begin;unfold start in Begin;rewrite D in Begin.
   exists 2;split;[exact Begin|cbn;lia].
 - destruct Ar as[Count Ar]. rename Ar into Wa.
   assert(D:shape s=One)by(apply (@degree_exact s v One);exact Count).
   destruct(Ia Wa rs _ Tail)as[ra[pa[Ta[Pa[Ga Ra]]]]].
   exists ra,(make s v One [pa]);split;[congruence|split;[constructor;assumption|split]].
   { intros w All;inversion All as[|? ? V Ws];subst;unfold row_width in V;cbn[snd]in V.
     destruct(Ga w Ws)as[Ha W1];clear Ws;rename W1 into Ws. split;[apply width_make;split;[assumption|repeat constructor;assumption]|exact Ws]. }
   intro o.
   pose proof(@entering A s v rs o)as Begin;unfold start in Begin;rewrite D in Begin.
   destruct(Ra (node(New(Wait1 s))[word v;o]))as[da[Qa Ca]].
   pose proof(@child1 A s pa (rows ra) (word v)  o)as Ha;unfold first in Ha;rewrite D in Ha.
   exists(2+(da+(1)));split;[|cbn [CompactRecords.nodes];lia].
   eapply W.link;[exact Begin|].
   eapply W.link;[exact Qa|];apply W.one;exact Ha.
 - destruct Ar as[Count Ar]. destruct Ar as[Wa Ar]. rename Ar into Wb.
   assert(D:shape s=Two)by(apply (@degree_exact s v Two);exact Count).
   destruct(Ia Wa rs _ Tail)as[ra[pa[Ta[Pa[Ga Ra]]]]].
   destruct(Ib Wb ra _ Ta)as[rb[pb[Tb[Pb[Gb Rb]]]]].
   exists rb,(make s v Two [pa;pb]);split;[congruence|split;[constructor;assumption|split]].
   { intros w All;inversion All as[|? ? V Ws];subst;unfold row_width in V;cbn[snd]in V.
     destruct(Ga w Ws)as[Ha W1];clear Ws;rename W1 into Ws. destruct(Gb w Ws)as[Hb W1];clear Ws;rename W1 into Ws. split;[apply width_make;split;[assumption|repeat constructor;assumption]|exact Ws]. }
   intro o.
   pose proof(@entering A s v rs o)as Begin;unfold start in Begin;rewrite D in Begin.
   destruct(Ra (node(New(Wait1 s))[word v;o]))as[da[Qa Ca]].
   pose proof(@child1 A s pa (rows ra) (word v)  o)as Ha;unfold first in Ha;rewrite D in Ha.
   destruct(Rb (node(New(Wait2 s))[word v;pa;o]))as[db[Qb Cb]].
   pose proof(@child2 A s pb (rows rb) (word v) pa o)as Hb;unfold second in Hb;rewrite D in Hb.
   exists(2+(da+(1+(db+(1)))));split;[|cbn [CompactRecords.nodes];lia].
   eapply W.link;[exact Begin|].
   eapply W.link;[exact Qa|];eapply W.link;[apply W.one;exact Ha|].
   eapply W.link;[exact Qb|];apply W.one;exact Hb.
 - destruct Ar as[Count Ar]. destruct Ar as[Wa Ar]. destruct Ar as[Wb Ar]. rename Ar into Wc.
   assert(D:shape s=Three)by(apply (@degree_exact s v Three);exact Count).
   destruct(Ia Wa rs _ Tail)as[ra[pa[Ta[Pa[Ga Ra]]]]].
   destruct(Ib Wb ra _ Ta)as[rb[pb[Tb[Pb[Gb Rb]]]]].
   destruct(Ic Wc rb _ Tb)as[rc[pc[Tc[Pc[Gc Rc]]]]].
   exists rc,(make s v Three [pa;pb;pc]);split;[congruence|split;[constructor;assumption|split]].
   { intros w All;inversion All as[|? ? V Ws];subst;unfold row_width in V;cbn[snd]in V.
     destruct(Ga w Ws)as[Ha W1];clear Ws;rename W1 into Ws. destruct(Gb w Ws)as[Hb W1];clear Ws;rename W1 into Ws. destruct(Gc w Ws)as[Hc W1];clear Ws;rename W1 into Ws. split;[apply width_make;split;[assumption|repeat constructor;assumption]|exact Ws]. }
   intro o.
   pose proof(@entering A s v rs o)as Begin;unfold start in Begin;rewrite D in Begin.
   destruct(Ra (node(New(Wait1 s))[word v;o]))as[da[Qa Ca]].
   pose proof(@child1 A s pa (rows ra) (word v)  o)as Ha;unfold first in Ha;rewrite D in Ha.
   destruct(Rb (node(New(Wait2 s))[word v;pa;o]))as[db[Qb Cb]].
   pose proof(@child2 A s pb (rows rb) (word v) pa o)as Hb;unfold second in Hb;rewrite D in Hb.
   destruct(Rc (node(New(Wait3 s))[word v;pa;pb;o]))as[dc[Qc Cc]].
   pose proof(@child3 A s pc (rows rc) (word v) pa pb o)as Hc;unfold third in Hc;rewrite D in Hc.
   exists(2+(da+(1+(db+(1+(dc+(1)))))));split;[|cbn [CompactRecords.nodes];lia].
   eapply W.link;[exact Begin|].
   eapply W.link;[exact Qa|];eapply W.link;[apply W.one;exact Ha|].
   eapply W.link;[exact Qb|];eapply W.link;[apply W.one;exact Hb|].
   eapply W.link;[exact Qc|];apply W.one;exact Hc.
 - destruct Ar as[Count Ar]. destruct Ar as[Wa Ar]. destruct Ar as[Wb Ar]. destruct Ar as[Wc Ar]. rename Ar into We.
   assert(D:shape s=Four)by(apply (@degree_exact s v Four);exact Count).
   destruct(Ia Wa rs _ Tail)as[ra[pa[Ta[Pa[Ga Ra]]]]].
   destruct(Ib Wb ra _ Ta)as[rb[pb[Tb[Pb[Gb Rb]]]]].
   destruct(Ic Wc rb _ Tb)as[rc[pc[Tc[Pc[Gc Rc]]]]].
   destruct(Ie We rc _ Tc)as[re[pe[Te[Pe[Ge Re]]]]].
   exists re,(make s v Four [pa;pb;pc;pe]);split;[congruence|split;[constructor;assumption|split]].
   { intros w All;inversion All as[|? ? V Ws];subst;unfold row_width in V;cbn[snd]in V.
     destruct(Ga w Ws)as[Ha W1];clear Ws;rename W1 into Ws. destruct(Gb w Ws)as[Hb W1];clear Ws;rename W1 into Ws. destruct(Gc w Ws)as[Hc W1];clear Ws;rename W1 into Ws. destruct(Ge w Ws)as[He W1];clear Ws;rename W1 into Ws. split;[apply width_make;split;[assumption|repeat constructor;assumption]|exact Ws]. }
   intro o.
   pose proof(@entering A s v rs o)as Begin;unfold start in Begin;rewrite D in Begin.
   destruct(Ra (node(New(Wait1 s))[word v;o]))as[da[Qa Ca]].
   pose proof(@child1 A s pa (rows ra) (word v)  o)as Ha;unfold first in Ha;rewrite D in Ha.
   destruct(Rb (node(New(Wait2 s))[word v;pa;o]))as[db[Qb Cb]].
   pose proof(@child2 A s pb (rows rb) (word v) pa o)as Hb;unfold second in Hb;rewrite D in Hb.
   destruct(Rc (node(New(Wait3 s))[word v;pa;pb;o]))as[dc[Qc Cc]].
   pose proof(@child3 A s pc (rows rc) (word v) pa pb o)as Hc;unfold third in Hc;rewrite D in Hc.
   destruct(Re (node(New(Wait4 s))[word v;pa;pb;pc;o]))as[de[Qe Ce]].
   assert(He:W.hit pos table(built pe (rows re) (node(New(Wait4 s))[word v;pa;pb;pc;o]))1(built(make s v Four [pa;pb;pc;pe])(rows re)o))by(apply W.firing;reflexivity).
   exists(2+(da+(1+(db+(1+(dc+(1+(de+(1)))))))));split;[|cbn [CompactRecords.nodes];lia].
   eapply W.link;[exact Begin|].
   eapply W.link;[exact Qa|];eapply W.link;[apply W.one;exact Ha|].
   eapply W.link;[exact Qb|];eapply W.link;[apply W.one;exact Hb|].
   eapply W.link;[exact Qc|];eapply W.link;[apply W.one;exact Hc|].
   eapply W.link;[exact Qe|];apply W.one;exact He.
Qed.
Corollary parse_tree {A:Set} x:RAMInput.arities x->@handles A x.
Proof. intros Ar rs tail Eq;destruct(@parse_tree_width A x Ar rs tail Eq)as[fs[p[E[P[_ Run]]]]];exists fs,p;auto. Qed.
Lemma widths_group ws w:Forall(fun x:list bool=>length x=w)ws->Forall(row_width w)(S.group ws).
Proof. induction ws as[ws IH]using(well_founded_induction_type(well_founded_ltof _ (@length(list bool))));intro All;
 destruct ws as[|a[|v[|e[|r ts]]]];try constructor;inversion All;subst;repeat match goal with H:Forall _ (_::_)|-_=>inversion H;subst;clear H end;
 [easy|apply IH;[unfold ltof;cbn[length];lia|assumption]]. Qed.
From PTSrk.ExplicitPTS Require RAMScope CompactRecords RAMFileLayout RAMLayout RAMEraseStorage.
Lemma accepted_syntax tree ws:S.accepted tree ws=true->exists x,RAMInput.arities x /\map Framing.code(records(map number ws))=spell x[].
Proof.
 destruct tree.
 - intro Good;apply S.tree_scope_exact in Good as[_[q[_ Tags]]];exists(RAMScope.claim_node q);split;[apply RAMScope.claim_arity|exact Tags].
 - intro Good;apply S.file_scope_exact in Good as[_[f[[_ Tags] _]]];exists(CompactRecords.library_node f);split;[apply RAMEraseStorage.shape_arity,(proj2(RAMFileLayout.file_form f))|exact Tags].
Qed.
Definition erows s:=Old(S.erows s).
Lemma row_rules p n:table(erows p)(erows n)=option_map(place erows)(Rows.table p n).
Proof. unfold erows;rewrite inherited,S.row_rules;destruct(Rows.table p n);[|reflexivity];cbn [option_map];now rewrite place_twice. Qed.
Lemma escaped {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename erows(@Rows.root A t))=source t.
Proof. unfold Rows.root,source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma packets_sub {A B:Set} rs(f:A->RAMPortGraph.term label B):sub_term f(rename erows(@Rows.fields A(S.packets rs)))=rows rs.
Proof. induction rs as[|[s v] rs IH];[reflexivity|];cbn [S.packets Rows.fields rows rename sub_term map];now rewrite IH,escaped. Qed.
Definition success {A:Set}(tree:RAMPortGraph.term label A)t o:=equation(node(New Parsed)[tree;source t])o.
Theorem after_scope_width {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 S.accepted tree ws=true->exists x syntax d,RAMInput.recover(records(map number ws))=Some x /\represents syntax x /\width_ok w syntax /\
 W.path pos table(equation(node(Old(S.New S.Scoped))[source t])(node(New Open)[o]))d d(success syntax t o)/\d<=40*(q+1)*(w+1).
Proof.
 intros q h Width Rg E Good;destruct(@accepted_syntax tree ws Good)as[x[Ar Tags]].
 assert(Lex:R.rows_ok ws=true).
 { destruct(R.rows_ok ws)eqn:Bad;[reflexivity|];unfold S.accepted,F.accepted_frame in Good;rewrite(R.malformed_rejected ws Bad)in Good;discriminate. }
 assert(Le:Forall(fun x:list bool=>length x<=w)ws) by(eapply Forall_impl;[|exact Width];cbn;intros;lia).
 destruct(@S.lexical_groups ws w Lex Le)as[Scan[Names[Count _]]];fold q in Count.
 assert(G:Forall R.legal_leaf(words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros y _;right;eauto|
   apply Forall_forall;intros y H;apply repeat_spec in H;now left]. }
 destruct(@Rows.visit_bank unit h t Rg G Rows.ScopeReserved [] (var tt))as[v[Read VisitCost]].
 rewrite E,Rows.input_columns in Read;fold(Rows.unfold_scope ws)in Read;rewrite Scan in Read.
 pose proof(@W.transferred _ _ _ _ erows(fun _:unit=>node(row Rows.Finish)[node(New Begin)[o]])
 Rows.positive pos Rows.table table(fun _=>eq_refl)row_rules _ _ _ _ Read)as Visit.
 cbn [Rows.visiting Rows.returned Rows.ret fst snd graft place rename sub_graph sub_term map] in Visit.
 rewrite !escaped,packets_sub in Visit.
 rewrite Tags in Names;destruct(@parse_tree_width A x Ar (S.group ws) [] Names)as[rs[syntax[Empty[Shape[PW Go]]]]];destruct rs;[|discriminate].
 destruct(Go (node(New Finish)[source t;o]))as[d[Run C]]. exists x,syntax,(1+(v+(2+(d+2))));split;[now apply recover_complete|split;[exact Shape|split;[apply(proj1(PW w(widths_group Width)))|split]]].
 - eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Visit|].
   eapply W.link;[eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]|].
   eapply W.link;[exact Run|];eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity].
 - pose proof(f_equal (@length(option tag)) Names)as L;rewrite length_map,spelled_length in L;cbn [length]in L.
   pose proof(R.work_exact Rg)as Visits;rewrite E,R.words_fee in Visits;fold q in Visits.
   pose proof(length_uniform _ ws Width)as Len;fold q in Len;rewrite Len in Visits.
   pose proof(padded_capacity q)as Cap;fold h in Cap.
   pose proof(regular_length _ _ Rg)as T;rewrite E,length_app,length_map,repeat_length in T;fold q in T.
   clear -L C Count VisitCost Visits T Cap;nia.
Qed.
Theorem after_scope {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 S.accepted tree ws=true->exists x syntax d,RAMInput.recover(records(map number ws))=Some x /\represents syntax x /\
 W.path pos table(equation(node(Old(S.New S.Scoped))[source t])(node(New Open)[o]))d d(success syntax t o)/\d<=40*(q+1)*(w+1).
Proof. intros q h Width Rg E Good;destruct(@after_scope_width A tree w ws t o Width Rg E Good)as[x[p[d[R[P[_[Go Cost]]]]]]];exists x,p,d;auto. Qed.
Lemma source_sub {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename Old(@S.source A t))=source t.
Proof. unfold S.source,source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition bank {A:Set} tree t(o:RAMPortGraph.term label A):=graft Old(fun _:unit=>node(New Open)[o])(@S.bank unit tree t(var tt)).
Definition outcome {A:Set} b t ws(o:RAMPortGraph.term label A)g:=if b:bool then exists x pt,
 RAMInput.recover(records(map number ws))=Some x /\represents pt x /\g=success pt t o else g=equation(node(hd E)[])o.
Definition width_outcome {A:Set} w b t ws(o:RAMPortGraph.term label A)g:=if b:bool then exists x pt,
 RAMInput.recover(records(map number ws))=Some x /\represents pt x /\width_ok w pt /\g=success pt t o else g=equation(node(hd E)[])o.
Theorem connected_syntax_width {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\width_outcome w(S.accepted tree ws)t ws o g/\d<=662*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@S.connected_scope unit tree w ws t (var tt) Q Width Rg E)as[a[P Charge]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Open)[o])S.pos pos S.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Scope.
 fold(bank tree t o)in Scope;fold q in Charge;destruct(S.accepted tree ws)eqn:Good;cbn [S.final graft place rename sub_graph sub_term map]in Scope.
 - rewrite source_sub in Scope;destruct(@after_scope_width A tree w ws t o Width Rg E Good)as[x[pt[b[Recover[Shape[Safe[P2 Bound]]]]]]];fold q in Bound.
   exists(success pt t o),(a+b);split;[eapply W.link;eassumption|split;[exists x,pt;auto|nia]].
 - exists(equation(node(hd NetWords.E)[])o),(a+1);split;[eapply W.link;[exact Scope|apply W.one,W.firing;reflexivity]|split;[reflexivity|nia]].
Qed.
Theorem connected_syntax {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\outcome(S.accepted tree ws)t ws o g/\d<=662*(q+1)*(w+1).
Proof. intros q h Q Width Rg E;destruct(@connected_syntax_width A tree w ws t o Q Width Rg E)as[g[d[P[R C]]]];exists g,d;split;[exact P|split;[|exact C]].
 unfold width_outcome in R;unfold outcome;destruct(S.accepted tree ws);[destruct R as[x[pt[U[V[_ G]]]]];exists x,pt;auto|exact R]. Qed.
Definition controls:=[Open;Begin;Next;Built;Finish;Last;Parsed]++flat_map(fun s=>[Get s;Wait1 s;Wait2 s;Wait3 s;Wait4 s;
 Syntax s Zero;Syntax s One;Syntax s Two;Syntax s Three;Syntax s Four])R.smalls.
Lemma finite_controls c:In c controls.
Proof. unfold controls;apply in_or_app;destruct c;try solve[left;cbn;tauto].
 all:right;apply in_flat_map;exists s;split;[apply R.all_small|try destruct d;cbn;tauto]. Qed.
Definition labels:=map Old (map S.Old F.frame_labels++map S.New S.controls)++map New controls.
Theorem finite_signature s:In s labels.
Proof. unfold labels;apply in_or_app;destruct s as [[x|x]|x].
 - left;apply in_map,in_or_app;left;apply in_map,F.finite_frame.
 - left;apply in_map,in_or_app;right;apply in_map,S.finite_controls.
 - right;apply in_map,finite_controls.
Qed.
Print Assumptions parse_tree.
Print Assumptions after_scope.
Print Assumptions connected_syntax.
Print Assumptions signature.
Print Assumptions finite_signature.
Print Assumptions storage_exact.
Print Assumptions connected_syntax_width.

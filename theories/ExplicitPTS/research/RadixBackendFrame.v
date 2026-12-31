From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace
 RAMPortGraft RAMPortInjection RAMPortFusion PRAMPortSignature NetNativeRules NetPortNative Framing RAMFrameLanes RecordCodec.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendRows RadixBackendFrameBits RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixBackendRecord.
Module Rows:=RadixBackendRows.
Module Bits:=RadixBackendFrameBits.
Module W:=RadixBackendWire.
Definition tag_of s := match which catalog (R.decode s) with Some t=>zero_payload t|None=>rSort 0 end.
Definition matches k s:=if kind_eq (fst(layout(tag_of s))) k then true else false.
Inductive frame:=Want(k:kind)|EndAt(limit:list bool).
Definition decoded (f:frame):task:=match f with Want k=>want k|EndAt e=>close(number e) end.
Definition row:Type:=(R.small*list bool)%type.
Definition record_at (r:row):=Cell (Some(tag_of(fst r)))(number(snd r)).
Definition push s e tail:=map Want (snd(layout(tag_of s)))++EndAt e::tail.
Lemma push_length s e st:length(push s e st)<=5+length st.
Proof. unfold push;rewrite length_app,length_map;destruct(tag_of s);cbn;lia. Qed.
Lemma decoded_push s e st:map decoded (push s e st)=Framing.fields (tag_of s)(number e)++map decoded st.
Proof. unfold push,Framing.fields;rewrite map_app,map_map;destruct(tag_of s);reflexivity. Qed.
Definition small_frame w f:=match f with Want _=>True|EndAt e=>length e<=w end.
Lemma push_small w s e st:length e<=w->Forall(small_frame w)st->Forall(small_frame w)(push s e st).
Proof. intros E S;unfold push;apply Forall_app;split;[apply Forall_map,Forall_forall;intros;exact I|constructor;assumption]. Qed.
Lemma increment_fits p:forall w,length p<=w->S(number p)<2^w->length(increment p)<=w.
Proof. induction p as [|[|] tl IH];intros [|w] L B;cbn [length number increment Nat.b2n] in *;cbn [Nat.pow] in B;try lia.
 simpl Nat.pow in B;specialize(IH w ltac:(lia) ltac:(lia));lia. Qed.

Inductive control:Set:=Open(k:kind)|Stop|Need(k:kind)|Close|Drive(s:bool)|Read(k:kind)(s:bool)|Last(s:bool)
 |Get(id:R.small)(s:bool)|AfterInc(s:bool)|AfterEnd|Clear(s:bool)|Verdict(s:bool)|Finish|Valid.
Inductive label:Set:=Old(x:Bits.label)|New(c:control).
Definition orig s:=Old(Bits.Old(Rows.Old s)).
Definition hd h:=orig(R.Data h).
Definition rf s:=Old(Bits.Old(Rows.New s)).
Definition op s:=Old(Bits.New s).
Definition pos k:=match k with Old s=>Bits.pos s|New Stop|New(Need _)|New Close|New(Verdict _)|New Valid=>true|_=>false end.
Definition aux k:=match k with Old s=>Bits.aux s|New Stop|New(Verdict _)=>0
 |New(Open _)|New(Need _)|New(Clear _)|New Valid=>1
 |New Close|New(Last _)|New Finish=>2|_=>3 end.
Fixpoint needs {A:Set} ks(tail:RAMPortGraph.term label A):=match ks with
 |[]=>tail|k::rs=>node(New(Need k))[needs rs tail] end.
Definition children {A:Set} id(limit tail:RAMPortGraph.term label A):=needs (snd(layout(tag_of id)))(node(New Close)[limit;tail]).
Definition bitword {A:Set} bs:=@datum label hd A (fun _=>node(hd E)[]) (stream bs).
Definition node0 {A:Set} (s:label):RAMPortGraph.term label A:=node s [].
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(Bits.table a b)
 |Old(Bits.Old(Rows.New Rows.Packed)),New(Open k)=>Some(equation(node(New(Need k))[node(New Stop)[]])
       (node(New(Drive true))[v 1;node(hd E)[];node(New Finish)[v 0;v 2]]))
 |Old(Bits.Old(Rows.Old(R.Data E))),New(Open _)=>Some(equation(node(hd E)[])(v 0))
 |New Stop,New(Drive s)=>Some(equation(v 0)(node(New(Last s))[v 1;v 2]))
 |New(Need k),New(Drive s)=>Some(equation(v 1)(node(New(Read k s))[v 0;v 2;v 3]))
 |New Close,New(Drive s)=>Some(equation(v 3)(node(op(Bits.EQ s))[v 0;node(New AfterEnd)[v 1;v 2;v 4]]))
 |Old(Bits.Old(Rows.New Rows.Empty)),New(Last s)=>Some(equation(v 0)(node(New(Clear s))[v 1]))
 |Old(Bits.Old(Rows.New Rows.Empty)),New(Read _ _)=>Some(equation(v 0)(node(New(Drive false))[node(rf Rows.Empty)[];v 1;v 2]))
 |Old(Bits.Old(Rows.New(Rows.Tag id))),New(Last _)=>Some(equation(v 0)(node(New(Get id false))[node(New Stop)[];v 1;v 2]))
 |Old(Bits.Old(Rows.New(Rows.Tag id))),New(Read k s)=>Some(equation(v 0)(node(New(Get id (s && matches k id)))[v 1;v 2;v 3]))
 |Old(Bits.Old(Rows.New Rows.Bound)),New(Get id s)=>Some(equation(v 3)(node(op Bits.Inc)[node(New(AfterInc s))[children id(v 0)(v 2);v 1;v 4]]))
 |Old(Bits.New(Bits.Return _)),New(AfterInc s)=>Some(equation(v 1)(node(New(Drive s))[v 2;v 0;v 3]))
 |Old(Bits.New(Bits.Return s)),New AfterEnd=>Some(equation(v 1)(node(New(Drive s))[v 2;v 0;v 3]))
 |Old(Bits.Old(Rows.Old(R.Data E))),New(Clear s)=>Some(equation(node(New(Verdict s))[])(v 0))
 |Old(Bits.Old(Rows.Old(R.Data(Digit _)))),New(Clear s)=>Some(equation(v 0)(node(New(Clear s))[v 1]))
 |New(Verdict true),New Finish=>Some(equation(node(New Valid)[v 0])(v 1))
 |New(Verdict false),New Finish=>Some(equation(v 0)(node(orig R.Drop)[node(orig R.EmitZero)[v 1]]))
 |_,_=>None end.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?9) end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as [p|p],n as [n|n];try reflexivity.
 all:repeat match goal with
 |x:Bits.label|-_=>destruct x |x:Rows.label|-_=>destruct x |x:R.symbol|-_=>destruct x
 |x:control|-_=>destruct x |x:Bits.op|-_=>destruct x|x:Rows.local|-_=>destruct x |x:head|-_=>destruct x end;try reflexivity.
 all:try match goal with s:R.small |- _ =>unfold tested,table,children;destruct(tag_of s);reflexivity end.
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity.
Qed.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(Bits.table x y).
Proof.
 destruct x as [[x|x]|x];destruct x;try destruct h;reflexivity.
Qed.
Theorem signature : rules_well_formed pos aux table 9.
Proof.
 intros p n g T;pose proof(local_rows p n)as H;destruct p as [p|p],n as [n|n].
 { rewrite inherited in T;destruct(Bits.table p n)as [z|]eqn:R0;try discriminate;inversion T;subst.
   destruct(embedded Old Bits.pos pos Bits.aux aux Bits.table 5 p n z (fun _=>eq_refl)(fun _=>eq_refl)Bits.signature R0)
     as [P [N [W [D [A B]]]]];repeat split;auto;lia. }
 all:cbn [tested] in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
  destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.
Fixpoint stack {A:Set} (st:list frame):RAMPortGraph.term label A:=match st with []=>node(New Stop)[]
 |Want k::xs=>node(New(Need k))[stack xs]|EndAt e::xs=>node(New Close)[bitword e;stack xs] end.
Fixpoint rows {A:Set}(xs:list row):RAMPortGraph.term label A:=match xs with []=>node(rf Rows.Empty)[]
 |(s,e)::rest=>node(rf (Rows.Tag s))[node(rf Rows.Bound)[bitword e;rows rest]] end.
Definition state {A:Set} st p rs ok(o:RAMPortGraph.term label A):=equation(stack st)(node(New(Drive ok))[rows rs;bitword p;o]).
Definition returned {A:Set} b(o:RAMPortGraph.term label A):=equation(node(New(Verdict b))[])o.
Lemma stack_push {A:Set} s e tl:@stack A (push s e tl)=children s(bitword e)(stack tl).
Proof. unfold push,children;destruct (tag_of s);reflexivity. Qed.
Lemma digit_sub {A B:Set} bs(f:A->RAMPortGraph.term label B):sub_term f(rename Old(@Bits.digits A bs))=bitword bs.
Proof. unfold Bits.digits,bitword;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma add_bit {A:Set} p (o:RAMPortGraph.term label A):exists d,
 W.path pos table (equation(bitword p)(node(op Bits.Inc)[o])) d d (equation(node(op(Bits.Return true))[bitword(increment p)])o) /\ d<=2*length p+1.
Proof.
 destruct(@Bits.carry unit p (var tt)) as [d [Run Cost]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old (fun _:unit=>o) Bits.pos pos Bits.table table
   (fun _=>eq_refl) inherited _ _ _ _ Run)as H;cbn [graft place rename sub_graph sub_term map Bits.ret] in H;now rewrite !digit_sub in H.
Qed.
Lemma equal_bit {A:Set} p q s(o:RAMPortGraph.term label A):exists d,
 W.path pos table (equation(bitword p)(node(op(Bits.EQ s))[bitword q;o])) d d
     (equation(node(op(Bits.Return(Bits.eq_state s p q)))[bitword p])o) /\ d<=3*length p+length q+2.
Proof.
 destruct(@Bits.compare unit p q s (var tt))as [d [Run Cost]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old (fun _:unit=>o) Bits.pos pos Bits.table table
   (fun _=>eq_refl) inherited _ _ _ _ Run)as H;cbn [graft place rename sub_graph sub_term map Bits.ret] in H;now rewrite !digit_sub in H.
Qed.
Lemma clear {A:Set} p s(o:RAMPortGraph.term label A):W.path pos table (equation(bitword p)(node(New(Clear s))[o]))
 (S(length p)) (S(length p)) (returned s o).
Proof. induction p;[apply W.one,W.firing;reflexivity|]. eapply W.step with(v:=1);[apply W.firing;reflexivity|exact IHp]. Qed.
Lemma exhausted {A:Set} p s(o:RAMPortGraph.term label A):exists d,W.path pos table (state [] p [] s o)d d(returned s o) /\ d<=length p+3.
Proof.
 exists(1+(1+S(length p)));split;[|lia]. eapply W.link;[apply W.one,W.firing;reflexivity|].
 eapply W.link;[apply W.one,W.firing;reflexivity|apply clear].
Qed.
Lemma missing {A:Set} k st p s(o:RAMPortGraph.term label A):W.path pos table
 (state(Want k::st)p [] s o) 2 2 (state st p [] false o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma close_frame {A:Set} e st p rs s(o:RAMPortGraph.term label A):exists d,W.path pos table
 (state(EndAt e::st)p rs s o)d d(state st p rs (Bits.eq_state s p e) o) /\d<=3*length p+length e+4.
Proof.
 destruct(equal_bit p e s (node(New AfterEnd)[stack st;rows rs;o]))as [d [Run Cost]].
 exists (1+(d+1));split;[|lia]. eapply W.link;[apply W.one,W.firing;reflexivity|].
 eapply W.link;[exact Run|apply W.one,W.firing;reflexivity].
Qed.
Definition wanted (k:option kind) st := match k with Some k=>Want k::st|None=>[] end.
Definition next_k k s id:=match k with Some k=>s && matches k id|None=>false end.
Lemma sub_children {A B:Set} (f:A->RAMPortGraph.term label B) id x y:
 sub_term f(children id x y)=children id(sub_term f x)(sub_term f y).
Proof. unfold children;destruct(tag_of id);reflexivity. Qed.
Lemma get_hit {A:Set} s id e stack rest p (o:RAMPortGraph.term label A):
 W.hit pos table (equation(node(rf Rows.Bound)[e;rest])(node(New(Get id s))[stack;p;o])) 1
 (equation p(node(op Bits.Inc)[node(New(AfterInc s))[children id e stack;rest;o]])).
Proof. apply W.firing;unfold encounter;cbn [rf pos table sub_graph sub_term map option_map];now rewrite sub_children. Qed.
Lemma take_frame {A:Set} k st p id e rs s(o:RAMPortGraph.term label A):(k=None->st=[])->exists d,W.path pos table
 (state(wanted k st)p((id,e)::rs)s o)d d(state(push id e st)(increment p)rs(next_k k s id)o) /\d<=2*length p+5.
Proof.
 intros Empty;set (f:=next_k k s id).
 destruct(add_bit p (node(New(AfterInc f))[stack(push id e st);rows rs;o]))as [d [Run Cost]].
 rewrite stack_push in Run. exists(1+(1+(1+(d+1))));split;[|lia].
 destruct k as [k|];[|specialize(Empty eq_refl);subst st];unfold f,next_k in * |- *.
 all:eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|];
   eapply W.link;[apply W.one,get_hit|];eapply W.link;[exact Run|];
   unfold state;rewrite stack_push;apply W.one,W.firing;reflexivity.
Qed.
Definition meaning st posn rs:=Framing.runs (map decoded st) (number posn) (map record_at rs).
Lemma finished_correct p : meaning [] p [].
Proof. constructor. Qed.
Lemma empty_extra p r rs:~meaning [] p (r::rs).
Proof. intro H;inversion H. Qed.
Lemma need_missing k st p:~meaning (Want k::st)p [].
Proof. intro H;inversion H. Qed.
Lemma end_exact e st p rs:meaning(EndAt e::st)p rs <-> number p=number e /\meaning st p rs.
Proof. unfold meaning;cbn [map decoded];split;[intro H;inversion H;subst;auto|intros[E G];rewrite E in *;now constructor]. Qed.
Lemma entry_exact k st p id e rs:meaning (Want k::st) p ((id,e)::rs) <->
 matches k id=true /\meaning (push id e st)(increment p)rs.
Proof.
 unfold meaning;rewrite decoded_push,increment_value;cbn [map decoded record_at fst snd].
 unfold matches;destruct(kind_eq (fst(layout(tag_of id))) k)as [<-|Diff].
 - split;[intro H;inversion H;subst;auto|intros [_ H];now constructor].
 - split;[intro H;inversion H;subst;contradiction|intros [H _];discriminate].
Qed.
Definition room w p (rs:list row) st:=length p<=w /\ number p+length rs<2^w /\
 Forall (fun r:row=>length(snd r)<=w)rs /\ Forall(small_frame w)st.
Lemma open_room w p id e rs st:room w p ((id,e)::rs) st->room w (increment p)rs(push id e st).
Proof.
 intros [L [M [Rows St]]];inversion Rows;subst;cbn [length] in M;cbn [snd] in *.
 split;[apply increment_fits;lia|];rewrite increment_value;split;[lia|];split;auto using push_small.
Qed.
Definition remaining (rs:list row)(st:list frame):=6*length rs+length st.
Lemma open_remaining id e rs st:remaining rs(push id e st)<remaining ((id,e)::rs) st.
Proof. unfold remaining;cbn [length];pose proof(push_length id e st);lia. Qed.
Lemma complete {A:Set} fuel w : forall st p rs s(o:RAMPortGraph.term label A),
 remaining rs st<fuel ->room w p rs st ->
 exists verdict d,W.path pos table (state st p rs s o) d d (returned verdict o) /\
 (verdict=true <-> s=true /\ meaning st p rs) /\ d<=fuel*(4*w+8).
Proof.
 induction fuel as [|fuel IH];intros st p rs s o Fuel Room;[lia|].
 destruct st as [|[k|e] st].
 - destruct rs as [|[id e] rs].
   + destruct(exhausted p s o)as [d [Run Cost]];exists s,d;split;[exact Run|].
     destruct Room as [L _];split;[intuition auto using finished_correct|cbn [Nat.mul];lia].
   + pose proof(open_remaining id e rs [])as Less;assert(K:remaining rs (push id e [])<fuel). { eapply Nat.lt_le_trans;[exact Less|now apply Nat.lt_succ_r]. }
     destruct(IH (push id e [])(increment p) rs false o K (@open_room w p id e rs [] Room))as [v [d [Tail [Ans Charge]]]].
     destruct(@take_frame A None [] p id e rs s o ltac:(auto))as [j [Read J]].
     exists v,(j+d);split;[eapply W.link;[exact Read|exact Tail]|].
     destruct Room as [L _];split;[rewrite Ans;pose proof(@empty_extra p (id,e)rs);intuition discriminate|cbn [Nat.mul];lia].
 - destruct rs as [|[id e] rs].
   + destruct Room as [L [M [Rows St]]];inversion St;subst;assert(R:room w p [] st)by (repeat split;assumption).
     destruct(IH st p [] false o ltac:(unfold remaining in *;cbn [length] in *;lia) R)as [v [d [Tail [Ans Charge]]]].
     exists v,(2+d);split;[eapply W.link;[apply missing|exact Tail]|];split.
     * rewrite Ans;pose proof(@need_missing k st p);intuition discriminate.
     * cbn [Nat.mul];lia.
   + assert (R:room w p ((id,e)::rs) st).
     { destruct Room as [L [M [Rows St]]];inversion St;subst;repeat split;assumption. }
     assert (K:remaining rs(push id e st)<fuel).
     { unfold remaining in *;cbn [length] in Fuel;pose proof(push_length id e st);lia. }
     destruct(IH (push id e st)(increment p)rs(s && matches k id)o K (@open_room w p id e rs st R))as [v [d [Tail [Ans Charge]]]].
     destruct(@take_frame A (Some k) st p id e rs s o ltac:(discriminate))as [j [Read J]].
     exists v,(j+d);split;[eapply W.link;[exact Read|exact Tail]|];split.
     * rewrite Ans,andb_true_iff,entry_exact;tauto.
     * destruct Room as [L _];cbn [Nat.mul];lia.
 - destruct Room as [L [M [Rows St]]];inversion St;subst;assert(R:room w p rs st)by(repeat split;assumption).
   destruct(IH st p rs (Bits.eq_state s p e)o ltac:(unfold remaining in *;cbn [length] in *;lia) R)as [v [d [Tail [Ans Charge]]]].
   destruct(close_frame e st p rs s o)as [j [CloseRun J]].
   exists v,(j+d);split;[eapply W.link;[exact CloseRun|exact Tail]|];split.
   + rewrite Ans,end_exact;unfold Bits.eq_state;rewrite andb_true_iff,Nat.eqb_eq;tauto.
   + cbn [small_frame] in *;cbn [Nat.mul];lia.
Qed.
Fixpoint group (ws:list(list bool)) : list row:=match ws with
 |op::_::e::_::xs=>(R.short op,e)::group xs|_=>[] end.
Fixpoint serial_fields (rs:list row) : list Rows.field:=match rs with []=>[]
 |(op,e)::xs=>Rows.OpField op::Rows.EndField e::serial_fields xs end.
Definition normalized r:=Cell (option_map zero_payload (code r)) (limit r).
Lemma normalized_scan fuel:forall todo p rs,scan fuel todo p(map normalized rs)=scan fuel todo p rs.
Proof.
 induction fuel;intros todo p rs;[reflexivity|];destruct todo as [|[k|e] tl];destruct rs as [|[[t|] endpos] rs];
 try reflexivity;cbn [map normalized scan code limit option_map].
 all:try(now rewrite IHfuel).
 rewrite chosen_layout;destruct(kind_eq (fst(layout t)) k);[|reflexivity].
 unfold Framing.fields;now rewrite chosen_layout,IHfuel.
 all:f_equal;apply (IHfuel _ _ (_::rs)).
Qed.
Lemma normalized_frame k rs:framed k(map normalized rs)=framed k rs.
Proof. unfold framed;rewrite length_map;apply normalized_scan. Qed.
Lemma clipped_tag op : which catalog (R.decode(R.short op))=which catalog (number op).
Proof. rewrite R.decoded;destruct(Nat.le_gt_cases(number op)64);[now rewrite Nat.min_r by lia|].
 rewrite Nat.min_l by lia;rewrite (R.which_large(n:=number op)) by lia;reflexivity. Qed.
Lemma group_row op a e r:R.exists_tag(unpack(number op)(number a)(number r))=true->
 record_at(R.short op,e)=normalized(Cell(unpack(number op)(number a)(number r))(number e)).
Proof.
 unfold record_at,normalized,unpack,tag_of;cbn [fst snd code limit];rewrite clipped_tag.
 destruct(number r=?0);destruct(which catalog (number op))as [t|];try discriminate.
 destruct t;cbn [load_arg zero_payload option_map];destruct(number a=?0);try discriminate;reflexivity.
Qed.
From Stdlib Require Import Arith.Wf_nat.
Lemma grouped ws w : R.rows_ok ws=true ->Forall(fun x:list bool=>length x<=w)ws ->
 Rows.unfold_rows ws=(Rows.AtReserved,serial_fields(group ws)) /\
 map record_at (group ws)=map normalized(records(map number ws)) /\
 length(group ws)<=length ws /\ Forall(fun r:row=>length(snd r)<=w)(group ws).
Proof.
 induction ws as [ws IH] using (well_founded_induction_type(well_founded_ltof _ (@length(list bool)))).
 rewrite R.raw_lexical,andb_true_iff;intros[A V] Width;destruct ws as [|op [|a [|e [|r xs]]]];try discriminate.
 - repeat split;constructor.
 - cbn [map] in A,V |- *;rewrite R.aligned_four in A;rewrite R.records_four in V |- *.
   cbn [forallb] in V;apply andb_true_iff in V as [Row Valid].
   inversion Width;subst;repeat match goal with F:Forall _ (_::_) |- _=>inversion F;subst;clear F end.
   assert (Lex:R.rows_ok xs=true) by (rewrite R.raw_lexical;now rewrite A,Valid).
   destruct (IH xs ltac:(unfold ltof;cbn [length];lia) Lex ltac:(assumption))as [U [N [Len Wd]]].
   cbn [group serial_fields map length];rewrite N,(@group_row op a e r Row).
   unfold Rows.unfold_rows in U |- *;cbn [fold_right];rewrite U;repeat split;auto;try lia;try (now constructor).
Qed.
Definition physical_bank {A:Set} t:=@datum label hd A (fun _=>node(hd E)[])t.
Definition opened {A:Set} k b t fs(o:RAMPortGraph.term label A):=if b:bool then
 equation(node(rf Rows.Packed)[physical_bank t;rows fs])(node(New(Open k))[o])
 else equation(node(hd E)[])(node(New(Open k))[o]).
Definition final {A:Set} b t(o:RAMPortGraph.term label A):=if b:bool then equation(node(New Valid)[physical_bank t])o
 else equation(node(hd E)[])o.
Definition emb s:=Old(Bits.Old(Rows.Old s)).
Lemma orig_rows p n:table(emb p)(emb n)=option_map(place emb)(R.tab p n).
Proof.
 unfold emb;rewrite inherited,Bits.inherited,Rows.inherited;destruct(R.tab p n);[|reflexivity].
 cbn [option_map];f_equal. do 2 rewrite RAMPortFusion.place_twice;reflexivity.
Qed.
Lemma saved {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename emb (@R.lit A t))=physical_bank t.
Proof. unfold R.lit,physical_bank;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma cleanup {A:Set} h t:regular h t->Forall R.legal_leaf (words t)->forall(o:RAMPortGraph.term label A),
 W.path pos table (equation(physical_bank t)(node(orig R.Drop)[node(orig R.EmitZero)[o]]))
 (R.drop_visits t+1)(R.drop_visits t+1)(equation(node(hd E)[])o).
Proof.
 intros Rg G o;pose proof(@R.discard_bank unit _ _ Rg G (var tt)) as Run.
 pose proof(@W.transferred _ _ _ _ emb (fun _:unit=>node(orig R.EmitZero)[o]) R.pos pos R.tab table
   (fun _=>eq_refl) orig_rows _ _ _ _ Run)as H;cbn [graft place rename sub_graph sub_term map R.discard R.gone] in H.
 rewrite saved in H;eapply W.link;[exact H|apply W.one,W.firing;reflexivity].
Qed.
Definition emb_rows s:=Old(Bits.Old s).
Lemma sub_saved {A B:Set} t(f:A->RAMPortGraph.term label B):sub_term f(rename emb_rows (@Rows.root A t))=physical_bank t.
Proof. unfold Rows.root,physical_bank;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma sub_fields {A B:Set} rs(f:A->RAMPortGraph.term label B):
 sub_term f(rename emb_rows (@Rows.fields A (serial_fields rs)))=rows rs.
Proof.
 induction rs as [|[s e] xs IH];[reflexivity|];cbn [serial_fields Rows.fields rows rename sub_term map].
 rewrite IH,sub_saved;reflexivity.
Qed.
Lemma inherit_rows p n:table(emb_rows p)(emb_rows n)=option_map(place emb_rows)(Rows.table p n).
Proof. unfold emb_rows;rewrite inherited,Bits.inherited;destruct(Rows.table p n);[|reflexivity];cbn [option_map];now rewrite place_twice. Qed.
Lemma runs_iff k xs:Framing.runs [want k] 0 xs <->framed k xs=true.
Proof.
 split;[intro R0;apply scan_complete;[exact R0|cbn [closings fold_right];lia]|apply scan_sound].
Qed.
Definition bank {A:Set} k t (o:RAMPortGraph.term label A):=equation(node(orig R.Ready)[physical_bank t])
  (node(orig R.Check)[node(rf Rows.Next)[node(New(Open k))[o]]]).
Definition accepted_frame k ws:=aligned(map number ws) && framed k(records(map number ws)).
Theorem connected_frame {A:Set} k w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w ->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists d,W.path pos table (bank k t o)d d(final(accepted_frame k ws)t o) /\ d<=120*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@Rows.connected_rows unit ws t h (var tt) Rg E)as [a [Read Bound]].
 pose proof(@W.transferred _ _ _ _ emb_rows (fun _:unit=>node(New(Open k))[o]) Rows.positive pos Rows.table table
    (fun _=>eq_refl)inherit_rows _ _ _ _ Read)as First.
 change(W.path pos table (equation(node(orig R.Ready)[sub_term (fun _:unit=>node(New(Open k))[o])(rename emb_rows(Rows.root t))])
  (node(orig R.Check)[node(rf Rows.Next)[node(New(Open k))[o]]])) a a
  (graft emb_rows (fun _:unit=>node(New(Open k))[o])(Rows.finish (R.rows_ok ws)t(Rows.unfold_rows ws)(var tt)))) in First.
 rewrite sub_saved in First;fold (bank k t o) in First.
 pose proof(length_uniform _ ws Width) as Len;fold q in Len;pose proof(padded_capacity q) as Cap;fold h in Cap.
 destruct(R.rows_ok ws)eqn:Good.
 - assert (Le:Forall(fun x:list bool=>length x<=w) ws) by (eapply Forall_impl;[|exact Width];cbn;intros;lia).
   destruct(@grouped ws w Good Le)as [U [N [Count Ends]]];fold q in Count.
   rewrite U in First;cbn [Rows.finish Rows.pack fst snd graft place rename sub_graph sub_term map] in First.
   rewrite sub_fields,sub_saved in First.
   assert (Room:room w [] (group ws)[Want k]).
   { unfold room;split;[cbn;lia|split;[change (length(group ws)<2^w);lia|split;[exact Ends|constructor;[exact I|constructor]]]]. }
   set (fuel:=6*length(group ws)+2).
   destruct(@complete A fuel w [Want k] [] (group ws) true (node(New Finish)[physical_bank t;o])
    ltac:(unfold remaining,fuel;cbn [length];lia) Room)as [b [d [Run [Correct Charge]]]].
   assert(B:b=accepted_frame k ws).
   { apply Bool.eq_true_iff_eq;rewrite Correct;unfold accepted_frame.
     pose proof Good as Lex;rewrite R.raw_lexical,andb_true_iff in Lex;destruct Lex as [Alg _];rewrite Alg;cbn [andb].
     unfold meaning;rewrite N;cbn [map decoded number];rewrite runs_iff,normalized_frame;tauto. }
   rewrite <-B; assert (Gate:W.path pos table (bank k t o) (a+(1+d))(a+(1+d))
       (returned b(node(New Finish)[physical_bank t;o]))).
   { eapply W.link;[exact First|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Run]. }
   destruct b.
   + exists ((a+(1+d))+1);split;[eapply W.link;[exact Gate|apply W.one,W.firing;reflexivity]|].
     unfold fuel in Charge;rewrite Len in Bound;clear -Charge Cap Count Bound;nia.
   + assert(G:Forall R.legal_leaf(words t)).
     { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
         apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
     exists ((a+(1+d))+(1+(R.drop_visits t+1)));split.
     * eapply W.link;[exact Gate|];eapply W.link;[apply W.one,W.firing;reflexivity|now apply (cleanup Rg G)].
     * pose proof (R.discard_cost Rg)as Drop;pose proof(R.work_exact Rg)as Visit;rewrite E,R.words_fee in Visit;fold q in Visit.
       pose proof(regular_length _ _ Rg)as T;rewrite E,length_app,length_map,repeat_length in T;fold q in T.
       unfold fuel in Charge;rewrite Len in Bound,Visit;clear -Count Drop Charge Cap T Visit Bound;nia.
 - assert (Bad:accepted_frame k ws=false) by (apply R.malformed_rejected;assumption).
   rewrite Bad;exists (a+1);split;[eapply W.link;[exact First|apply W.one,W.firing;reflexivity]|].
   rewrite Len in Bound;clear -Bound Cap;nia.
Qed.
From PTSrk.ExplicitPTS Require Import NetFrontPorts.
From PTSrk.ExplicitPTS.research Require RadixFront.
Inductive host:Set:=Core(s:label)|Word(s:NetWords.control)|Reader(s:NetBits.state)|Failure|Start(k:kind).
Definition host_data h:=Core(hd h).
Definition read_head s:=match s with Old(Bits.Old(Rows.Old(R.Data h)))=>Some h|_=>None end.
Definition split_ready s:=match s with Old(Bits.Old(Rows.Old R.Ready))=>true|_=>false end.
Definition positive s:=match s with Core k=>pos k|Failure=>true|_=>false end.
Definition arity s:=match s with Core k=>aux k|Word k=>S (NetWords.aux k)|Reader k=>S(NetBits.argc k)|Failure=>0|Start _=>1 end.
Definition launcher {A:Set} k (t o:RAMPortGraph.term host A):=equation(node(Core(orig R.Ready))[t])
  (node(Core(orig R.Check))[node(Core(rf Rows.Next))[node(Core(New(Open k)))[o]]]).
Definition rules c p n:=match n,p with
 |Core y,Core x=>option_map(place Core)(table x y)
 |Word k,Core x=>match read_head x with Some h=>wrow host_data Word (Core(orig R.Ready)) h k|_=>None end
 |Reader k,Core x=>match read_head x with Some h=>brow host_data Word Reader (Core(orig R.Ready)) Failure c h k|_=>None end
 |Start k,Core x=>if split_ready x then Some(launcher k (var 0)(var 1))else None
 |Start _,Failure=>Some(equation(node(host_data E)[])(var 0))
 |_,_=>None end.
Definition input c k bs:=RadixFront.input host_data Word Reader (Core(orig R.Ready)) Failure (Start k)c bs.
Definition port_result b t:=place Core(final b t (var tt)).
Lemma renamed_bank t:NetWords.wires t=[]->@rename _ _ Core unit(physical_bank t)=RadixFront.literal host_data t.
Proof.
 unfold physical_bank,RadixFront.literal;induction t;intro W0;cbn [NetWords.wires] in W0;try discriminate;
   repeat match goal with H:_++_=[] |- _=>apply app_eq_nil in H as [? ?] end;
   cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3 by assumption;reflexivity.
Qed.
Lemma host_path {A:Set} c (g h:graph label A) d v:W.path pos table g d v h->
 RAMPortTrace.path positive (rules c)(place Core g)d v (place Core h).
Proof. intro Run;apply W.physical in Run;induction Run;[apply RAMPortTrace.idle|].
 eapply RAMPortTrace.step;[|exact IHRun];eapply (disjoint_round Core pos positive table(rules c));try exact H;intros;reflexivity. Qed.
Theorem serial_framing c k ws:0<c->Forall(fun x:list bool=>length x=width c(length ws))ws->
 exists t d,RAMPortTrace.path positive (rules c)(input c k(concat ws))d d(port_result (accepted_frame k ws)t) /\
 NetWords.words t=map stream ws++repeat Blank (2^Nat.log2_up(length ws)-length ws) /\ d<=(620+121*c)*(length(concat ws)+1).
Proof.
 intros C Width;destruct(serial_bit_bank c ws C Width)as [r[t[Front[Rg[E B]]]]].
 set(q:=length ws)in *;set(w:=width c q)in *.
 assert(Q:q<2^w).
 { pose proof(ex_bound q)as [_ U];unfold w,width;assert(exponent q<=c*exponent q)by nia.
   eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia. }
 destruct(@connected_frame unit k w ws t (var tt) Q Width Rg E)as [d [Run Charge]];fold q in Charge.
 assert (Good:Forall R.legal_leaf (words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
    apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 assert (Launch:RAMPortTrace.path positive (rules c)
   (RadixFront.state host_data Word Reader (Core(orig R.Ready)) Failure (Start k)(Pack(Answer t))) 1 1 (place Core(bank k t(var tt)))).
 { apply RAMPortTrace.one,firing;unfold RadixFront.state,RadixFront.entry,bank;cbn [bit_frame word_frame body map List.app place rename].
   rewrite renamed_bank by (eapply R.no_wires;eassumption);reflexivity. }
 exists t,(r+(1+d));split.
 - eapply RAMPortTrace.link;[|eapply RAMPortTrace.link;[exact Launch|]].
   + exact (@RadixFront.prefix_path host host_data Word Reader (Core(orig R.Ready)) Failure (Start k) positive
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
Proof. destruct x as [[[x|x]|x]|x];try discriminate;destruct x;try discriminate;cbn [read_head];intro H;inversion H;reflexivity. Qed.
Lemma known_ready x:split_ready x=true->x=orig R.Ready.
Proof. destruct x as [[[x|x]|x]|x];try discriminate;destruct x;try discriminate;reflexivity. Qed.
Theorem host_signature c:rules_well_formed positive arity (rules c)(9+c).
Proof.
 intros p n rhs T;destruct n as [y|k|b| |k],p as [x|ww|bb| |kk];try discriminate.
 - cbn [rules] in T;destruct(table x y)as[g|]eqn:R0;try discriminate;inversion T;subst.
   destruct(embedded Core pos positive aux arity table 9 x y g (fun _=>eq_refl)(fun _=>eq_refl) signature R0)
     as [P [N [W0 [D [A B]]]]];repeat split;auto;lia.
 - cbn [rules] in T;destruct(read_head x)as[h|]eqn:H;try discriminate;rewrite(known_data x H).
   destruct (@valid_word host host_data Word (Core(orig R.Ready)) Failure arity (fun _=>eq_refl)
     (fun _=>ltac:(cbn;lia)) eq_refl eq_refl h k rhs T) as [W0 [D [A B]]];repeat split;auto;lia.
 - cbn [rules] in T;destruct(read_head x)as[h|]eqn:H;try discriminate;rewrite(known_data x H).
   destruct (@valid_bit host host_data Word Reader (Core(orig R.Ready)) Failure arity (fun _=>eq_refl)
     (fun _=>ltac:(cbn;lia))(fun _=>ltac:(cbn;lia)) eq_refl eq_refl c h b rhs T) as [W0 [D [A B]]];repeat split;auto;lia.
 - cbn [rules] in T;destruct(split_ready x)eqn:H;try discriminate;rewrite(@known_ready x H);inversion T;subst.
   repeat split;try reflexivity;cbn;lia.
 - inversion T;subst;repeat split;try reflexivity;cbn;lia.
Qed.
Definition project s:=match s with Core x=>read_head x|_=>None end.
Corollary serial_reject c k ws:0<c->Forall(fun x:list bool=>length x=width c(length ws))ws->accepted_frame k ws=false->
 exists d,RAMPortTrace.path positive (rules c)(input c k (concat ws))d d(RadixFront.result host_data []) /\
 RadixFront.observe project(RadixFront.result host_data [])=Some [] /\d<=(620+121*c)*(length(concat ws)+1).
Proof. intros C W0 Bad;destruct(@serial_framing c k ws C W0)as[t[d[P[_ Cost]]]];rewrite Bad in P;exists d;auto. Qed.
Theorem impossible_length c k bs:0<c->(forall q,length bs<>Serial.bits c q)->
 exists d,RAMPortTrace.path positive(rules c)(input c k bs)d d(RadixFront.result host_data []) /\
 RadixFront.observe project(RadixFront.result host_data [])=Some [] /\ d<=(31+4*c)*(length bs+2).
Proof.
 exact (@RadixFront.impossible_length host host_data Word Reader (Core(orig R.Ready)) Failure (Start k) positive (rules c)c
   arity eq_refl eq_refl (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)
   (fun _ _=>eq_refl)(fun _ _=>eq_refl)eq_refl eq_refl eq_refl project(fun _=>eq_refl)bs).
Qed.
Print Assumptions complete.
Print Assumptions connected_frame.
Print Assumptions serial_framing.
Print Assumptions host_signature.
Print Assumptions serial_reject.
Print Assumptions impossible_length.
Definition sides:=[Rows.AtReserved;Rows.AtEnd;Rows.AtArg;Rows.AtOp;Rows.ScopeReserved;Rows.ScopeEnd;Rows.ScopeArg;Rows.ScopeOp].
Definition kinds:=[raw;Framing.term;trail;arrows;ctx;claim;library].
Lemma any_side p:In p sides. Proof. destruct p;cbn;tauto. Qed.
Lemma any_kind k:In k kinds. Proof. destruct k;cbn;tauto. Qed.
Definition row_controls:=map Rows.Tag R.smalls++map Rows.Scan sides++map Rows.Look sides++map Rows.Returned sides++
 [Rows.Next;Rows.Send;Rows.Empty;Rows.Bound;Rows.LeftChild;Rows.Rejoin;Rows.Copy;Rows.BitBack false;Rows.BitBack true;
  Rows.Copied;Rows.SaveEnd;Rows.SaveTag;Rows.SaveArg;Rows.SaveScopeTag;Rows.Payload;Rows.Finish;Rows.Packed].
Definition row_labels:=map Rows.Old R.core_symbols++map Rows.New row_controls.
Lemma finite_rows s:In s row_labels.
Proof.
 destruct s as [x|x];unfold row_labels;apply in_or_app;[left;apply in_map,R.finite_core|right;apply in_map].
 destruct x;unfold row_controls;repeat rewrite in_app_iff;
 try solve[left;apply in_map,R.all_small|right;left;apply in_map,any_side|
 right;right;left;apply in_map,any_side|right;right;right;left;apply in_map,any_side].
 all:do 4 right;try destruct b;cbn;tauto.
Qed.
Definition bit_labels:=map Bits.Old row_labels++map Bits.New
 [Bits.Inc;Bits.EQ false;Bits.EQ true;Bits.Right false false;Bits.Right true false;Bits.Right false true;
  Bits.Right true true;Bits.High false;Bits.High true;Bits.Return false;Bits.Return true;Bits.Prepend false;Bits.Prepend true;Bits.Dec;Bits.GT false;Bits.GT true;Bits.MoreGT false;Bits.MoreGT true;
  Bits.ReadGT false false;Bits.ReadGT false true;Bits.ReadGT true false;Bits.ReadGT true true].
Lemma finite_bits s:In s bit_labels.
Proof. destruct s as [x|x];unfold bit_labels;apply in_or_app;[left;apply in_map,finite_rows|right;apply in_map].
 destruct x;repeat match goal with b:bool|-_=>destruct b end;cbn;tauto. Qed.
Definition frame_controls:=map Open kinds++map Need kinds++R.both(fun b=>map (fun k=>Read k b)kinds)++
 R.both(fun b=>map(fun s=>Get s b)R.smalls)++
 [Stop;Close;Drive true;Drive false;Last true;Last false;AfterInc true;AfterInc false;AfterEnd;
  Clear true;Clear false;Verdict true;Verdict false;Finish;Valid].
Definition frame_labels:=map Old bit_labels++map New frame_controls.
Lemma finite_frame s:In s frame_labels.
Proof.
 destruct s as [x|x];unfold frame_labels;apply in_or_app;[left;apply in_map,finite_bits|right;apply in_map].
 destruct x;unfold frame_controls;repeat rewrite in_app_iff;
 try solve[left;apply in_map,any_kind|right;left;apply in_map,any_kind|
 right;right;left;apply(@R.pick control (fun b=>map (fun kk=>Read kk b)kinds) s);apply in_map_iff;exists k;auto using any_kind|
 right;right;right;left;apply(@R.pick control (fun b=>map (fun ss=>Get ss b)R.smalls) s);apply in_map_iff;exists id;auto using R.all_small].
 all:do 4 right;try destruct s;cbn;tauto.
Qed.
Definition labels:=map Core frame_labels++map Start kinds++
 map Word [Wrap;Restore;Level;Second;Gather;Odd;Twin;Return]++
 map Reader [Boundary;Remaining;Grow;NetBits.Extra;ReadExtra;Width;ReadWidth;DropN;DropR;
   Discard;More;Group;Marks;ReadGroup;DropMarks]++[Failure].
Theorem finite_host s:In s labels.
Proof.
 unfold labels;repeat rewrite in_app_iff;destruct s as [s|w|b| |k].
 - left;apply in_map,finite_frame.
 - right;right;left;apply in_map;destruct w;cbn;tauto.
 - do 3 right;left;apply in_map;destruct b;cbn;tauto.
 - do 4 right;now left.
 - right;left;apply in_map,any_kind.
Qed.
Print Assumptions finite_host.

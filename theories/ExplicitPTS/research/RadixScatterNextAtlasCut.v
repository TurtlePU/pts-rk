From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixScatterNextResolve RadixScatterNextAtlasStream RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixScatterNextAtlasHost RadixScatterNextSeamPorts RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixScatterNextAtlasHost. Module M:=RadixScatterNextSeamPorts.
Inductive cmd:Set:=Open|Close|Walk|Scan|Visit|Copy|Restore(b:bool)|Cloned|Cut(live nominate:bool)
 |Trash|Drop|Cleared|Continue(nominate:bool)|Inc(c:bool)|Put(b:bool)|Bumped|Resume|Join(live nominate:bool)
 |ViewDone|WrapView|PrependView|AtlasDone|Separated|Source|Window.
Inductive symbol:Set:=Old(a:H.symbol)|Cmd(c:cmd).
Definition sort s:=Old(H.sort s).
Definition positive s:=match s with Old a=>H.positive a|Cmd Cloned|Cmd Cleared|Cmd Bumped|Cmd ViewDone|Cmd AtlasDone|Cmd Separated|Cmd Source|Cmd Window=>true|_=>false end.
Definition arity s:=match s with Old a=>H.arity a|Cmd Open|Cmd Close|Cmd Walk|Cmd Scan|Cmd Cloned|Cmd Drop|Cmd Resume|Cmd WrapView|Cmd Window=>2
 |Cmd Visit|Cmd(Continue _)|Cmd ViewDone|Cmd PrependView|Cmd AtlasDone|Cmd Source=>3|Cmd Separated=>4|Cmd(Cut _ _)=>6
 |Cmd(Join l n)=>RadixPorts.width l+RadixPorts.width n+1|Cmd Cleared=>0|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(sort RadixPorts.Branch)[head;tail].
Fixpoint list_wire {A:Set}(xs:list(term symbol A)):=match xs with []=>z|x::xs=>cell x(list_wire xs)end.
Definition keep {X:Type}(b:bool)(x:X):list X:=if b then [x]else [].
Definition discard {X:Type}(b:bool)(xs:list X):=if b then []else xs.
Definition garbage {A:Set} l n (lo hi src probe block:term symbol A):=discard l [lo;hi;src]++discard n [probe;block].
Definition optional_cons {A:Set} (b:bool)(p t:term symbol A):=if b then cell p t else t.
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Old(H.New H.Labeled),Open=>Some(equation(v 1)(bus Walk[v 2;bus Close[v 0;v 3]]))
 |Cmd AtlasDone,Close=>Some(equation(bus Separated[v 3;v 0;v 1;v 2])(v 4))
 |Old(H.Old(H.P.Sort RadixPorts.Branch)),Walk=>Some(equation(v 0)(bus Scan[v 2;bus WrapView[v 1;v 3]]))
 |Old(H.Old(H.P.Sort RadixPorts.EndKey)),Walk=>Some(equation(bus AtlasDone[v 0;z;z])(v 1))
 |Cmd ViewDone,WrapView=>Some(equation(v 3)(bus Walk[v 0;bus PrependView[v 1;v 2;v 4]]))
 |Cmd AtlasDone,PrependView=>Some(equation(bus AtlasDone[v 0;cell(v 3)(v 1);cell(v 4)(v 2)])(v 5))
 |Old(H.Old(H.P.Sort RadixPorts.Branch)),Scan=>Some(equation(v 0)(bus Visit[v 1;v 2;v 3]))
 |Old(H.Old(H.P.Sort RadixPorts.EndKey)),Scan=>Some(equation(bus ViewDone[v 0;z;z])(v 1))
 |Old(H.Mark(M.Row l n)),Visit=>Some(equation(v 1)(bus Copy[bus(Cut l n)[v 0;v 2;v 3;v 4;v 5;v 6]]))
 |Old(H.Old(H.P.Sort(RadixPorts.Digit b))),Copy=>Some(equation(v 0)(bus Copy[bus(Restore b)[v 1]]))
 |Old(H.Old(H.P.Sort RadixPorts.EndKey)),Copy=>Some(equation(bus Cloned[z;z])(v 0))
 |Cmd Cloned,Restore b=>Some(equation(bus Cloned[bit b(v 0);bit b(v 1)])(v 2))
 |Cmd Cloned,Cut l n=>Some(equation(list_wire(garbage l n(v 2)(v 0)(v 3)(v 1)(v 4)))(bus Trash[bus(Continue n)[v 6;v 5;
    bus(Join l n)(keep l(bus Source[v 2;v 0;v 3])++keep n(bus Window[v 1;v 4])++[v 7])]]))
 |Old(H.Old(H.P.Sort RadixPorts.Branch)),Trash=>Some(equation(v 0)(bus Drop[v 1;v 2]))
 |Old(H.Old(H.P.Sort RadixPorts.EndKey)),Trash=>Some(equation(bus Cleared[])(v 0))
 |Old(H.Old(H.P.Sort(RadixPorts.Digit _))),Drop=>Some(equation(v 0)(bus Drop[v 1;v 2]))
 |Old(H.Old(H.P.Sort RadixPorts.EndKey)),Drop=>Some(equation(v 0)(bus Trash[v 1]))
 |Cmd Cleared,Continue n=>Some(equation(v 0)(bus(Inc n)[bus Resume[v 1;v 2]]))
 |Old(H.Old(H.P.Sort(RadixPorts.Digit b))),Inc c=>Some(equation(v 0)(bus(Inc(b && c))[bus(Put(xorb b c))[v 1]]))
 |Old(H.Old(H.P.Sort RadixPorts.EndKey)),Inc _=>Some(equation(bus Bumped[z])(v 0))
 |Cmd Bumped,Put b=>Some(equation(bus Bumped[bit b(v 0)])(v 1))
 |Cmd Bumped,Resume=>Some(equation(v 1)(bus Scan[v 0;v 2]))
 |Cmd ViewDone,Join l n=>Some(equation(bus ViewDone[v 0;optional_cons l(v 3)(v 1);
    optional_cons n(v(3+RadixPorts.width l))(v 2)])(v(3+RadixPorts.width l+RadixPorts.width n)))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Old b=>match x with Old a=>option_map(place Old)(H.table a b)|_=>None end end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?10)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[s|j]|j|j]|j],c;try destruct s;try destruct j;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 10.
Proof. intros x y g E;destruct y as[b|c];[destruct x as[a|a];try discriminate|].
 - assert(Hit:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old H.positive positive H.arity arity H.table 5 a b g (fun _=>eq_refl)(fun _=>eq_refl)H.signature);exact E).
   change(option_map(place Old)(H.table a b)=Some g)in E;destruct(H.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in Hit;rewrite regraph_size;destruct(@H.signature _ _ _ R)as(_&_&_&_&_&Size);intuition lia.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma copy {A:Set} bs:forall(o:term symbol A),line(equation(word bs)(bus Copy[o]))(2*length bs+1)(equation(bus Cloned[word bs;word bs])o).
Proof. induction bs as[|b bs IH];intro o;[apply RadixScatterNextLinearTrace.once;reflexivity|]. cbn [length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH(bus(Restore b)[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma inc {A:Set} bs:forall c(o:term symbol A),line(equation(word bs)(bus(Inc c)[o]))(2*length bs+1)
 (equation(bus Bumped[word(digits(length bs)(number bs+Nat.b2n c))])o).
Proof. induction bs as[|b bs IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length number];rewrite inc_word;replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH(b&&c)(bus(Put(xorb b c))[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma drop {A:Set} bs(next o:term symbol A):line(equation(word bs)(bus Drop[next;o]))(S(length bs))(equation next(bus Trash[o])).
Proof. induction bs;[apply RadixScatterNextLinearTrace.once;reflexivity|eapply RadixScatterNextLinearTrace.fire;[reflexivity|exact IHbs]]. Qed.
Lemma trash {A:Set} f xs(o:term symbol A):Forall(fun bs=>length bs=f)xs->line(equation(list_wire(map (@word A)xs))(bus Trash[o]))
 ((f+2)*length xs+1)(equation(bus Cleared[])o).
Proof. induction 1 as[|bs xs L T IH];[rewrite Nat.mul_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length];replace((f+2)*S(length xs)+1)with(S((S f)+((f+2)*length xs+1)))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[rewrite <-L;apply drop|exact IH]. Qed.
Fixpoint nominations k rs:list(nat*nat):=match rs with []=>[]|p::tl=>let tail:=nominations k tl in
 if M.chosen k p tl then (upper p,upper p/2^k)::tail else tail end.
Lemma selected k rs:map snd(nominations k rs)=M.selected k rs.
Proof. induction rs as[|p rs IH];[reflexivity|cbn [nominations M.selected];destruct(M.chosen k p rs);cbn;congruence]. Qed.
Definition don {A:Set} f p:=bus Source[@word A(digits f(lower p));word(digits f(upper p));word(digits f(source p))].
Definition nom {A:Set} f (p:nat*nat):=bus Window[@word A(digits f(fst p));word(digits f(snd p))].
Definition seamed {A:Set} k f rs:=rename Old(@H.seamed A k f rs).
Definition view_in {A:Set} k f rs i(o:term symbol A):=equation(seamed k f rs)(bus Scan[word(digits f i);o]).
Definition view_out {A:Set} k f rs i(o:term symbol A):=equation(bus ViewDone[word(digits f(i+length(nominations k rs)));
 list_wire(map(don f)(filter live rs));list_wire(map(nom f)(nominations k rs))])o.
Definition dels k p tl:=(if live p then 0 else 3)+(if M.chosen k p tl then 0 else 2).
Fixpoint view_charge f k rs:=match rs with []=>1|p::tl=>(4*f+9+(f+2)*dels k p tl)+view_charge f k tl end.
Definition garbage_words f l n lo hi src block:=discard l[digits f lo;digits f hi;digits f src]++discard n[digits f hi;digits f block].
Lemma trash_row {A:Set} f l n lo hi src b(o:term symbol A):
 line(equation(list_wire(garbage l n(word(digits f lo))(word(digits f hi))(word(digits f src))(word(digits f hi))(word(digits f b))))(bus Trash[o]))
 ((f+2)*((if l then 0 else 3)+(if n then 0 else 2))+1)(equation(bus Cleared[])o).
Proof. pose proof(@trash A f(garbage_words f l n lo hi src b)o)as T;destruct l,n;apply T;repeat constructor;apply digits_length. Qed.
Lemma incr_word {A:Set} f i c(o:term symbol A):i<2^f->line(equation(word(digits f i))(bus(Inc c)[o]))(2*f+1)
 (equation(bus Bumped[word(digits f(i+Nat.b2n c))])o).
Proof. intro Fit;pose proof(@inc A(digits f i)c o)as T;now rewrite digits_length,digits_number in T by assumption. Qed.
Lemma copy_word {A:Set} f hi(o:term symbol A):line(equation(word(digits f hi))(bus Copy[o]))(2*f+1)(equation(bus Cloned[word(digits f hi);word(digits f hi)])o).
Proof. pose proof(@copy A(digits f hi)o)as T;now rewrite digits_length in T. Qed.
Lemma nested_word {A:Set} bs:rename Old(rename H.mark(@M.word A bs))=word bs.
Proof. unfold M.word;rewrite !rename_twice;reflexivity. Qed.
Lemma node_wire {A:Set} k f p rs:@seamed A k f(p::rs)=cell(node(Old(H.Mark(M.Row(live p)(M.chosen k p rs))))
 [word(digits f(lower p));word(digits f(upper p));word(digits f(source p));word(digits f(upper p/2^k))])(seamed k f rs).
Proof. unfold seamed,H.seamed;cbn [M.rows M.cell M.bus rename map];rewrite !nested_word;reflexivity. Qed.
Lemma row_in {A:Set} k f p tl i(o:term symbol A):view_in k f(p::tl)i o=equation(cell(node(Old(H.Mark(M.Row(live p)(M.chosen k p tl))))
 [word(digits f(lower p));word(digits f(upper p));word(digits f(source p));word(digits f(upper p/2^k))])(seamed k f tl))(bus Scan[word(digits f i);o]).
Proof. unfold view_in;now rewrite node_wire. Qed.
Theorem cut_view {A:Set} k f rs:forall i(o:term symbol A),i+length(nominations k rs)<2^f->
 line(view_in k f rs i o)(view_charge f k rs)(view_out k f rs i o).
Proof. induction rs as[|p tl IH];intros i o Bound.
 - cbn [view_out];unfold view_out;cbn [nominations length];rewrite Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - set(l:=live p);set(n:=M.chosen k p tl);set(cnt:=i+Nat.b2n n).
   assert(L:length(nominations k(p::tl))=Nat.b2n n+length(nominations k tl))by(cbn [nominations];fold n;destruct n;reflexivity).
   set(frame:=bus(Join l n)(keep l(don f p)++keep n(nom f(upper p,upper p/2^k))++[o])).
   set(res:=bus Resume[seamed k f tl;frame]);set(nxt:=bus(Continue n)[word(digits f i);seamed k f tl;frame]).
   pose proof(@trash_row A f l n(lower p)(upper p)(source p)(upper p/2^k)nxt)as Clear.
   pose proof(@incr_word A f i n res ltac:(lia))as Count;specialize(IH cnt frame ltac:(unfold cnt;lia)).
   fold cnt in Count. cbn [view_charge];unfold dels;fold l n.
   replace(4*f+9+(f+2)*((if l then 0 else 3)+(if n then 0 else 2))+view_charge f k tl)with
    (S(S((2*f+1)+S(((f+2)*((if l then 0 else 3)+(if n then 0 else 2))+1)+S((2*f+1)+S(view_charge f k tl+1))))))by lia.
   rewrite row_in;do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   eapply RadixScatterNextLinearTrace.join;[apply copy_word|].
   eapply RadixScatterNextLinearTrace.fire with(g:=(equation(list_wire(garbage l n(word(digits f(lower p)))(word(digits f(upper p)))(word(digits f(source p)))(word(digits f(upper p)))(word(digits f(upper p/2^k)))))(bus Trash[nxt]))).
   + unfold frame,nxt;fold l n;destruct l,n;reflexivity.
   + eapply RadixScatterNextLinearTrace.join;[exact Clear|].
     eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. eapply RadixScatterNextLinearTrace.join;[exact Count|].
     eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. eapply RadixScatterNextLinearTrace.join;[exact IH|].
     apply RadixScatterNextLinearTrace.once;unfold view_out;rewrite L;unfold cnt;replace(i+(Nat.b2n n+length(nominations k tl)))with(i+Nat.b2n n+length(nominations k tl))by lia.
     cbn [filter nominations];unfold frame;fold l n;destruct l,n;reflexivity.
Qed.
Definition windows k v:=nominations k(prefix 0 v).
Definition donors v:=intervals 0 v.
Definition total_windows k vs:=fold_right Nat.add 0(map(fun v=>length(windows k v))vs).
Definition lists {A X:Set}(f:X->term symbol A)(xs:list(list X)):=list_wire(map(fun row=>list_wire(map f row))xs).
Definition labels {A:Set} k f vs:=rename Old(@H.labels A k f vs).
Definition outer {A:Set} k f vs i(o:term symbol A):=equation(labels k f vs)(bus Walk[word(digits f i);o]).
Definition closed {A:Set} k f vs i(o:term symbol A):=equation(bus AtlasDone[word(digits f(i+total_windows k vs));
 lists(don f)(map donors vs);lists(nom f)(map(windows k)vs)])o.
Fixpoint outer_charge k f vs:=match vs with []=>1|v::tl=>view_charge f k(prefix 0 v)+outer_charge k f tl+3 end.
Theorem cut_views {A:Set} k f vs:forall i(o:term symbol A),i+total_windows k vs<2^f->
 line(outer k f vs i o)(outer_charge k f vs)(closed k f vs i o).
Proof. induction vs as[|v vs IH];intros i o Bound.
 - unfold closed;change(total_windows k [])with 0;rewrite Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - set(next:=bus WrapView[labels k f vs;o]);set(save:=bus PrependView[list_wire(map(don f)(donors v));list_wire(map(nom f)(windows k v));o]).
   change(i+(length(windows k v)+total_windows k vs)<2^f)in Bound.
   pose proof(@cut_view A k f(prefix 0 v)i next ltac:(fold(windows k v);lia))as V.
   specialize(IH(i+length(windows k v))save ltac:(lia));cbn [outer_charge].
   replace(view_charge f k(prefix 0 v)+outer_charge k f vs+3)with(S(view_charge f k(prefix 0 v)+S(outer_charge k f vs+1)))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[exact V|].
   eapply RadixScatterNextLinearTrace.fire with(g:=outer k f vs(i+length(windows k v))save).
   + unfold view_out;rewrite writes;reflexivity.
   + eapply RadixScatterNextLinearTrace.join;[exact IH|];apply RadixScatterNextLinearTrace.once.
     unfold closed;change(total_windows k(v::vs))with(length(windows k v)+total_windows k vs);rewrite Nat.add_assoc;reflexivity.
Qed.
Definition entry {A:Set} k f vs i(o:term symbol A):=equation(rename Old(@H.atlas A f vs))(node(Old(H.New H.Walk))[word(RadixScatterNextSeams.mask k f);bus Open[word(digits f i);o]]).
Definition separated {A:Set} k f vs i(o:term symbol A):=equation(bus Separated[word(RadixScatterNextSeams.mask k f);word(digits f(i+total_windows k vs));lists(don f)(map donors vs);lists(nom f)(map(windows k)vs)])o.
Definition charge k f vs:=H.atlas_charge f vs+outer_charge k f vs+2.
Lemma ground_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma base_word {A:Set} bs:rename Old(@H.word A bs)=word bs.
Proof. unfold H.word;rewrite rename_twice;reflexivity. Qed.
Lemma ground_raw {A B:Set}(t:A->term symbol B)f v:sub_term t(rename Old(@H.raw A f v))=rename Old(@H.raw B f v).
Proof. induction v as[|[s n]v IH];[reflexivity|].
 change(cell(node(sort RadixPorts.Single)[sub_term t(rename Old(H.word(digits f s)));sub_term t(rename Old(H.word(digits f n)))])(sub_term t(rename Old(H.raw f v)))=
 cell(node(sort RadixPorts.Single)[rename Old(H.word(digits f s));rename Old(H.word(digits f n))])(rename Old(H.raw f v)));now rewrite !base_word,!ground_word,IH. Qed.
Lemma ground_atlas {A B:Set}(t:A->term symbol B)f vs:sub_term t(rename Old(@H.atlas A f vs))=rename Old(@H.atlas B f vs).
Proof. induction vs as[|v vs IH];[reflexivity|].
 change(cell(sub_term t(rename Old(H.raw f v)))(sub_term t(rename Old(H.atlas f vs)))=cell(rename Old(H.raw f v))(rename Old(H.atlas f vs)));now rewrite ground_raw,IH. Qed.
Lemma ground_seamed {A B:Set}(t:A->term symbol B)k f rs:sub_term t(@seamed A k f rs)=@seamed B k f rs.
Proof. induction rs as[|p rs IH];[reflexivity|]. rewrite !node_wire;cbn [sub_term cell map];rewrite !ground_word,IH;reflexivity. Qed.
Lemma ground_labels {A B:Set}(t:A->term symbol B)k f vs:sub_term t(@labels A k f vs)=@labels B k f vs.
Proof. induction vs as[|v vs IH];[reflexivity|]. change(cell(sub_term t(seamed k f(prefix 0 v)))(sub_term t(labels k f vs))=cell(seamed k f(prefix 0 v))(labels k f vs));now rewrite ground_seamed,IH. Qed.
Theorem extract {A:Set} k f vs i(o:term symbol A):k<=f->Forall(fun v=>extent v<2^f)vs->i+total_windows k vs<2^f->
 line(entry k f vs i o)(charge k f vs)(separated k f vs i o).
Proof. intros K Fit C;set(next:=bus Open[word(digits f i);o]);set(save:=bus Close[word(RadixScatterNextSeams.mask k f);o]).
 pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old H.positive positive H.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>next)_ _ _ (@H.annotate unit k f vs K Fit(var tt)))as Mark.
 change(line(equation(sub_term(fun _:unit=>next)(rename Old(H.atlas f vs)))(node(Old(H.New H.Walk))[sub_term(fun _:unit=>next)(rename Old(H.word(RadixScatterNextSeams.mask k f)));next]))
 (H.atlas_charge f vs)(equation(node(Old(H.New H.Labeled))[sub_term(fun _:unit=>next)(rename Old(H.word(RadixScatterNextSeams.mask k f)));sub_term(fun _:unit=>next)(labels k f vs)])next))in Mark.
 rewrite ground_atlas,!base_word,!ground_word,ground_labels in Mark.
 unfold charge;replace(H.atlas_charge f vs+outer_charge k f vs+2)with(H.atlas_charge f vs+S(outer_charge k f vs+1))by lia.
 eapply RadixScatterNextLinearTrace.join;[exact Mark|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(cut_views k f vs i save C)|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Lemma view_bound f k rs:view_charge f k rs<=(9*f+19)*length rs+1.
Proof. induction rs as[|p rs IH];[cbn;lia|]. cbn [view_charge length];unfold dels;destruct(live p),(M.chosen k p rs);nia. Qed.
Theorem work_bound f k vs:charge k f vs<=(17*f+35)*piece_count vs+(3*f+13)*length vs+4.
Proof. assert(T:outer_charge k f vs<=(9*f+19)*piece_count vs+4*length vs+1).
 { unfold piece_count;induction vs as[|v vs IH];[cbn;lia|];cbn [outer_charge map fold_right length];pose proof(view_bound f k(prefix 0 v))as V;rewrite M.prefix_length in V;nia. }
 unfold charge,H.atlas_charge;nia. Qed.
Theorem catalog_windows k v:map snd(windows k v)=crossing_blocks 0(widths v)(2^k).
Proof. unfold windows;rewrite selected,M.selected_pieces;apply RadixScatterNextSeams.nomination_exact;pose proof(Nat.pow_nonzero 2 k ltac:(lia));lia. Qed.
Print Assumptions signature.
Print Assumptions extract.
Print Assumptions work_bound.
Print Assumptions catalog_windows.

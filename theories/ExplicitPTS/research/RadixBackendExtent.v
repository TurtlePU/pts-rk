From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode TreeEncoding CompactRecords RAMLayout RAMFileLayout
 RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion
 PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendRows RadixBackendFrame RadixBackendScope RadixBackendSyntax RadixBackendRelocate RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixBackendRecord. Module Rows:=RadixBackendRows. Module F:=RadixBackendFrame.
Module S:=RadixBackendScope. Module T:=RadixBackendSyntax. Module B:=RadixBackendRelocate. Module W:=RadixBackendWire.

(** The original root's exclusive end is the record count in both
    layouts. The cursor consumes the first three leaves of the old bank,
    retains the third word, and erases the remainder of that bank. *)
Inductive stage:=First|Second|Third.
Inductive control:Set:=Open|Seek(s:stage)|Visit(s:stage)|Back(s:stage)|Clean|Next|Nil|Cons|Got|Carry(tree:bool)|Sized(tree:bool).
Inductive label:Set:=Old(s:B.label)|New(c:control).
Definition hd h:=Old(B.hd h).
Definition incore s:=Old(B.Old(T.Old(S.eorig s))).
Definition pos k:=match k with Old s=>B.pos s|New Nil|New Cons|New Got|New(Sized _)=>true|_=>false end.
Definition aux k:=match k with Old s=>B.aux s|New Nil=>0|New Open|New(Seek _)|New Got=>1|New Next|New(Carry _)|New(Sized _)=>3|_=>2 end.
Definition source {A:Set} t:=@datum label hd A (fun _=>node(hd E)[])t.
Fixpoint pending {A:Set} ts:RAMPortGraph.term label A:=match ts with []=>node(New Nil)[]|t::rest=>node(New Cons)[source t;pending rest]end.
Definition seeking {A:Set} s ts(o:RAMPortGraph.term label A):=equation ts (node(New(Seek s))[o]).
Definition sweeping {A:Set} ts p(o:RAMPortGraph.term label A):=equation ts(node(New Clean)[p;o]).
Definition found {A:Set} p(o:RAMPortGraph.term label A):=equation(node(New Got)[p])o.
Definition table x y:option(graph label nat):=let v:=@var label nat in match x,y with
 |Old a,Old b=>option_map(place Old)(B.table a b)
 |Old(B.New(B.Ready mode)),New Open=>Some(seeking First(node(New Cons)[v 2;node(New Nil)[]])(node(New(Carry mode))[v 0;v 1;v 3]))
 |Old(B.Old(T.Old(S.Old(F.Old(S.Bits.Old(Rows.Old(R.Data E))))))),New Open=>Some(equation(node(hd E)[])(v 0))
 |New Cons,New(Seek s)=>Some(equation(v 0)(node(New(Visit s))[v 1;v 2]))
 |Old(B.Old(T.Old(S.Old(F.Old(S.Bits.Old(Rows.Old(R.Data F))))))),New(Visit s)=>Some(seeking s (node(New Cons)[v 0;node(New Cons)[v 1;v 2]])(v 3))
 |Old(B.Old(T.Old(S.Old(F.Old(S.Bits.Old(Rows.Old(R.Data L))))))),New(Visit s)=>match s with
   |First=>Some(equation(v 0)(node(incore R.Drop)[node(New(Back Second))[v 1;v 2]]))
   |Second=>Some(equation(v 0)(node(incore R.Drop)[node(New(Back Third))[v 1;v 2]]))
   |Third=>Some(sweeping(v 1)(v 0)(v 2))end
 |Old(B.Old(T.Old(S.Old(F.Old(S.Bits.Old(Rows.Old R.Gone)))))),New(Back s)=>Some(seeking s(v 0)(v 1))
 |New Nil,New Clean=>Some(found(v 0)(v 1))
 |New Cons,New Clean=>Some(equation(v 0)(node(incore R.Drop)[node(New Next)[v 1;v 2;v 3]]))
 |Old(B.Old(T.Old(S.Old(F.Old(S.Bits.Old(Rows.Old R.Gone)))))),New Next=>Some(sweeping(v 0)(v 1)(v 2))
 |New Got,New(Carry mode)=>Some(equation(node(New(Sized mode))[v 1;v 2;v 0])(v 3))
 |_,_=>None end.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(B.table x y).
Proof. destruct x as [[[[[[x|x]|x]|x]|x]|x]|x];destruct x;try destruct h;reflexivity. Qed.
Lemma orig_rules x y:table(incore x)(incore y)=option_map(place incore)(R.tab x y).
Proof. unfold incore;rewrite inherited,B.inherited,T.inherited,S.orig_rules;destruct(R.tab x y);[|reflexivity];cbn [option_map];now rewrite !place_twice. Qed.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&bound_ok g && graph_arity aux g &&(size g<=?8)end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as[p|p],n as[n|n];try reflexivity.
 all:repeat match goal with |x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:F.label|-_=>destruct x
 |x:S.Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:R.symbol|-_=>destruct x|x:head|-_=>destruct x
 |x:B.control|-_=>destruct x|x:stage|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof.
 intros p n g Q;pose proof(local_rows p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in Q;destruct(B.table p n)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   apply (embedded Old B.pos pos B.aux aux B.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)B.signature R0). }
 all:cbn [tested] in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P N] F0] B0] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma rescued {A B0:Set} t(f:A->RAMPortGraph.term label B0):sub_term f(rename incore(@R.lit A t))=source t.
Proof. unfold R.lit,source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition legal t:=(exists h,regular h t) /\Forall R.legal_leaf (words t).
Lemma drop {A:Set} t:legal t->forall(o:RAMPortGraph.term label A),W.path pos table
 (equation(source t)(node(incore R.Drop)[o]))(R.drop_visits t)(R.drop_visits t)(equation(node(incore R.Gone)[])o).
Proof. intros[[h H] G] o;pose proof(@R.discard_bank unit _ _ H G (var tt))as P;
 pose proof(@W.transferred _ _ _ _ incore(fun _:unit=>o)R.pos pos R.tab table(fun _=>eq_refl)orig_rules _ _ _ _ P)as Run.
 cbn [R.discard R.gone graft place rename sub_graph sub_term map] in Run;now rewrite rescued in Run. Qed.
Lemma drop_leaf {A:Set} w:R.legal_leaf w->forall(o:RAMPortGraph.term label A),W.path pos table
 (equation(source w)(node(incore R.Drop)[o]))(pred(R.drop_leaf w))(pred(R.drop_leaf w))(equation(node(incore R.Gone)[])o).
Proof. intros[->|[bs ->]]o;[apply W.one,W.firing;reflexivity|].
 pose proof(@R.discard_word unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ incore(fun _:unit=>o)R.pos pos R.tab table(fun _=>eq_refl)orig_rules _ _ _ _ P)as Run.
 cbn [R.discard R.gone graft place rename sub_graph sub_term map] in Run;rewrite rescued in Run;
 unfold R.drop_leaf;rewrite R.word_read;exact Run. Qed.
Definition fee ts:=fold_right(fun t n=>R.drop_visits t+2+n)0 ts.
Lemma cleanup {A:Set} ts:Forall legal ts->forall p(o:RAMPortGraph.term label A),W.path pos table
 (sweeping(pending ts)p o)(1+fee ts)(1+fee ts)(found p o).
Proof.
 induction 1 as[|t ts Atom Legal IH];intros p o;[apply W.one,W.firing;reflexivity|].
 replace(1+fee(t::ts))with(1+(R.drop_visits t+(1+(1+fee ts))))by(unfold fee;cbn[fold_right];lia).
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply(drop Atom)|];eapply W.link;[apply W.one,W.firing;reflexivity|apply IH].
Qed.
Definition left s:=match s with First=>2|Second=>1|Third=>0 end.
Fixpoint branches(t:NetWords.tree):=match t with Fork a b=>1+branches a+branches b|_=>1 end.
Definition size ts:=fold_right(fun t n=>branches t+n)0 ts.
Definition all_words ts:=flat_map NetWords.words ts.
Lemma take_word {A:Set}:forall ts,Forall legal ts->forall s w,nth_error(all_words ts)(left s)=Some w->forall(o:RAMPortGraph.term label A),
 exists d,W.path pos table(seeking s(pending ts)o)d d(found(source w)o)/\ d<=3*size ts+fee ts+1.
Proof.
 intros ts;induction ts as [ts IH]using(well_founded_induction_type(well_founded_ltof _ size)).
 intros Legal s w At o;destruct ts as[|t ts];[destruct s;discriminate|];inversion Legal as[|? ? [[h Rg] G] Tail];subst.
 inversion Rg as[ww|hh l r Lf Rf];subst.
 - cbn [all_words flat_map words List.app]in At;fold(all_words ts)in At;inversion G as[|? ? Wd _];subst.
   destruct s;cbn [left nth_error]in At.
   1,2:let nx:=match goal with |-context[seeking First _ _]=>constr:(Second)|_=>constr:(Third)end in
    destruct(IH ts ltac:(unfold ltof,size;cbn [fold_right branches];lia) Tail nx w At o)as[d[P C]];
    exists(1+(1+(pred(R.drop_leaf ww)+(1+d))));split;
    [do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply(drop_leaf Wd)|];eapply W.link;[apply W.one,W.firing;reflexivity|exact P]|
     unfold size,fee in *;cbn [fold_right branches R.drop_visits];lia].
   injection At as ->;exists(1+(1+(1+fee ts)));split.
   + do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);apply cleanup,Tail.
   + unfold size,fee;cbn [fold_right branches R.drop_visits];lia.
 - cbn [words]in G;apply Forall_app in G as[G1 G2];assert(Leg:Forall legal(l::r::ts))by(repeat constructor;eauto).
   assert(At':nth_error(all_words(l::r::ts))(left s)=Some w)by(unfold all_words in *;cbn [flat_map words]in *;now rewrite app_assoc).
   destruct(IH(l::r::ts)ltac:(unfold ltof,size;cbn [fold_right branches];lia) Leg s w At' o)as[d[P C]].
   exists(1+(1+d));split;[do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);exact P|].
   unfold size,fee in *;cbn [fold_right branches R.drop_visits]in *;lia.
Qed.
Lemma regular_branches h t:regular h t->branches t+1=2*2^h.
Proof. induction 1;cbn [branches Nat.pow];lia. Qed.
Lemma count_word mode ws x n:S.accepted mode ws=true->B.extracted mode(records(map number ws))x n->
 exists bs,nth_error ws 2=Some bs /\number bs=CompactRecords.nodes x.
Proof.
 intros Good Data;set(xs:=records(map number ws))in *.
 assert(Canon:exists orig,xs=RAMLayout.emit 0 orig[] /\CompactRecords.nodes orig=CompactRecords.nodes x).
 { destruct mode;cbn [B.extracted] in Data.
   - destruct Data as[cl[D[-> _]]];apply RAMScope.decode_exact in D as[Fr Tags]. exists(original(local_claim cl));split;[|symmetry;apply scratch_size].
     apply canonical_input;[apply(proj2(TreeFramed.shaped _))|rewrite (proj1(TreeFramed.shaped _));apply framing_exact;assumption|now rewrite claim_is_local].
   - destruct Data as[f[Pr[-> _]]];unfold S.accepted,F.accepted_frame in Good;repeat rewrite andb_true_iff in Good;
     destruct Good as[[_ Fr] Sc];fold xs in Fr;destruct(RecordContents.framed_file_total _ Fr)as[z[Z Rep]];rewrite Pr in Z;injection Z as X;subst z.
     exists(library_node f);split;[now apply file_offsets|reflexivity]. }
 destruct Canon as[orig[Eq Count]]. assert(Top:exists t tl,xs=Framing.Cell(Some t)(CompactRecords.nodes orig)::tl)by(rewrite Eq;destruct orig;do 2 eexists;reflexivity).
 destruct Top as[k[tl Top]];unfold xs in Top;destruct ws as[|a[|b[|e[|r rest]]]];try discriminate.
 exists e;split;[reflexivity|];cbn [map]in Top;rewrite R.records_four in Top;inversion Top;congruence.
Qed.
Lemma ground_source {U A D:Set} (j:T.label->U)t (f:A->RAMPortGraph.term U D):
 sub_term f(rename j(@T.source A t))=rename j(@T.source D t).
Proof. unfold T.source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma ground_syntax {U A D:Set} (j:T.label->U)x pt:T.represents pt x->forall (f:A->RAMPortGraph.term U D),
 sub_term f(rename j pt)=rename j(@B.replace_tree A D pt).
Proof.
 induction 1;intro f;unfold T.make,B.replace_tree;cbn [rename sub_term map];unfold T.word;
 change (sub_term(fun _:A=>node(T.hd E)[])(@T.source A(stream v)))with(@B.replace_tree A D (@T.source A(stream v)));
 rewrite B.replace_source,ground_source;f_equal;repeat f_equal;auto.
Qed.
Definition syntax s:=Old(B.Old s).
Lemma bank_sub {A D:Set} t(f:A->RAMPortGraph.term label D):sub_term f(rename Old(@B.source A t))=source t.
Proof. unfold B.source,source;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Fixpoint marks {A:Set} n:RAMPortGraph.term label A:=match n with 0=>node(Old(B.New B.Base))[]|S n=>node(Old(B.New B.Tick))[marks n]end.
Lemma marks_sub {A D:Set} n(f:A->RAMPortGraph.term label D):sub_term f(rename Old(@B.marks A n))=marks n.
Proof. induction n;cbn[B.marks marks rename sub_term map];rewrite ?IHn;reflexivity. Qed.
Definition sized {A:Set} tree(pt:RAMPortGraph.term T.label A)n bs o:=equation(node(New(Sized tree))[rename syntax pt;marks n;source(stream bs)])o.
Definition bank {A:Set} tree t(o:RAMPortGraph.term label A):=graft Old(fun _:unit=>node(New Open)[o])(@B.bank unit tree t(var tt)).
Definition outcome {A:Set} tree ws (o:RAMPortGraph.term label A)g:=if S.accepted tree ws then exists x (pt:RAMPortGraph.term T.label A)n bs,
 B.extracted tree(records(map number ws))x n /\T.represents pt x /\ nth_error ws 2=Some bs /\number bs=CompactRecords.nodes x /\g=sized tree pt n bs o
 else g=equation(node(hd E)[])o.
Definition width_outcome {A:Set} w tree ws (o:RAMPortGraph.term label A)g:=if S.accepted tree ws then exists x (pt:RAMPortGraph.term T.label A)n bs,
 B.extracted tree(records(map number ws))x n /\T.represents pt x /\T.width_ok w pt /\nth_error ws 2=Some bs /\number bs=CompactRecords.nodes x /\g=sized tree pt n bs o
 else g=equation(node(hd E)[])o.
Theorem connected_extent_width {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\width_outcome w tree ws o g/\d<=720*(q+1)*(w+1).
Proof.
 intros q h Q Width Rg E;destruct(@B.connected_relocation_width unit tree w ws t (var tt) Q Width Rg E)as[g[d[P[Good Charge]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Open)[o])B.pos pos B.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Relocate.
 fold(bank tree t o)in Relocate;fold q in Charge;unfold B.width_outcome in Good;unfold width_outcome;destruct(S.accepted tree ws)eqn:OK.
 - destruct Good as[x[p[n[Read[Rep[Bound ->]]]]]];cbn [B.ready graft place rename sub_graph sub_term map] in Relocate;
   rewrite bank_sub,marks_sub,rename_twice in Relocate;fold syntax in Relocate;
   rewrite (@ground_syntax _ _ _ syntax x p Rep)in Relocate.
   assert(P':T.represents (@B.replace_tree unit A p)x)by(exact(proj1(@B.sub_syntax unit A x p Rep (fun _=>node(B.hd NetWords.E)[])))).
   assert(Sz:T.width_ok w(@B.replace_tree unit A p))by(exact(@B.replace_width unit A x p Rep w Bound)).
   destruct(@count_word tree ws x n OK Read)as[bs[At Val]].
   assert(Leaf:Forall R.legal_leaf(words t)).
   { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros y _;right;eauto|
     apply Forall_forall;intros y H;apply repeat_spec in H;now left]. }
   assert(Index:nth_error(all_words[t])(left First)=Some(stream bs)).
   { unfold all_words;cbn [flat_map left];rewrite app_nil_r,E,nth_error_app1 by(rewrite length_map;apply nth_error_Some;congruence).
     now rewrite nth_error_map,At. }
   assert(Legal:Forall legal[t])by(constructor;[split;eauto|constructor]).
   set(hold:=node(New(Carry tree))[rename syntax(@B.replace_tree unit A p);marks n;o]).
   destruct(@take_word A [t] Legal First (stream bs) Index hold)as[a[Take Cost]].
   exists(sized tree(@B.replace_tree unit A p)n bs o),(d+(1+(a+1)));split.
   + eapply W.link;[exact Relocate|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Take|apply W.one,W.firing;reflexivity].
   + split;[do 4 eexists;repeat split;eassumption||reflexivity|].
     pose proof(regular_branches Rg)as Br;pose proof(R.discard_cost Rg)as DC;pose proof(R.work_exact Rg)as Visit;rewrite E,R.words_fee in Visit;fold q in Visit.
     pose proof(length_uniform _ ws Width)as Len;fold q in Len;rewrite Len in Visit;pose proof(padded_capacity q)as Cap;fold h in Cap.
     pose proof(regular_length _ _ Rg)as T0;rewrite E,length_app,length_map,repeat_length in T0;fold q in T0.
     unfold fee,size in Cost;cbn [fold_right]in Cost;clear -Charge Visit DC Cost Br Cap T0;nia.
 - subst g;cbn [graft place rename sub_graph sub_term map]in Relocate;exists(equation(node(hd NetWords.E)[])o),(d+1);split;
   [eapply W.link;[exact Relocate|apply W.one,W.firing;reflexivity]|split;[reflexivity|nia]].
Qed.
Theorem connected_extent {A:Set} tree w ws t(o:RAMPortGraph.term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank tree t o)d d g /\outcome tree ws o g/\d<=720*(q+1)*(w+1).
Proof. intros q h Q Width Rg E;destruct(@connected_extent_width A tree w ws t o Q Width Rg E)as[g[d[P[R C]]]];exists g,d;split;[exact P|split;[|exact C]].
 unfold width_outcome in R;unfold outcome;destruct(S.accepted tree ws);[destruct R as[x[pt[n[bs[U[V[_[At[N G]]]]]]]]];exists x,pt,n,bs;auto|exact R]. Qed.
Definition controls:=[Open;Seek First;Seek Second;Seek Third;Visit First;Visit Second;Visit Third;Back First;Back Second;Back Third;Clean;Next;Nil;Cons;Got;Carry false;Carry true;Sized false;Sized true].
Definition labels:=map Old B.labels++map New controls.
Theorem finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,B.finite_signature|right;apply in_map];destruct c;try destruct s;try destruct tree;cbn;tauto. Qed.
Print Assumptions take_word.
Print Assumptions count_word.
Print Assumptions connected_extent.
Print Assumptions signature.
Print Assumptions finite_signature.

From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixPorts RadixGatherPorts RadixOpenPorts RadixReplyTraversal SparseViewNames
 RadixScatterNextInputs RadixScatterNextMultiPiece RadixScatterNextResolve RadixScatterNextAllPieces RadixScatterNextPieceBank RadixCatalog RadixCatalogCost RadixPaddedGather.
From PTSrk.ExplicitPTS.research Require RadixScatterNextCatalogRows RadixScatterNextPackBanks RadixScatterNextTemplates RadixScatterNextAtlasPackets RadixScatterNextCatalogPlan RadixScatterNextShared
 RadixScatterNextLinearTrace RadixScatterNextPieceProgram RadixScatterNextPiecePairs RadixScatterNextAffinePorts RadixLevelGather RadixScatterNextSeams.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module V:=RadixScatterNextAtlasPackets. Module Y:=RadixScatterNextCatalogRows. Module B:=RadixScatterNextPackBanks. Module S:=RadixScatterNextShared. Module R:=S.R. Module A:=S.A. Module K:=S.K. Module P:=S.P.
Definition core k:=B.shared(S.Core k).
Definition word {X:Set} bs:=rename B.sort(@RadixPorts.bits X bs).
Definition img {X:Set}(g:unit->term B.symbol X)(t:term R.symbol unit):=sub_term g(rename B.render t).
Lemma im_node {X:Set}(g:unit->term B.symbol X)s ts:img g(node s ts)=node(B.render s)(map(img g)ts).
Proof. unfold img;cbn [rename sub_term];rewrite map_map;reflexivity. Qed.
Lemma im_word {X:Set}(g:unit->term B.symbol X)bs:img g(R.word bs)=word bs.
Proof. induction bs;[reflexivity|change(node(B.sort(RadixPorts.Digit a))[img g(R.word bs)]=node(B.sort(RadixPorts.Digit a))[word bs]);now rewrite IHbs]. Qed.
Lemma im_list {X:Set}(g:unit->term B.symbol X)xs:img g(R.listing xs)=B.listing(map(img g)xs).
Proof. induction xs;[reflexivity|change(B.cell(img g a)(img g(R.listing xs))=B.cell(img g a)(B.listing(map(img g)xs)));now rewrite IHxs]. Qed.
Lemma true_fuel {X:Set} n:@word X(repeat true n)=B.fuel n.
Proof. induction n;[reflexivity|change(@B.bit X(word(repeat true n))=B.bit(B.fuel n));now rewrite IHn]. Qed.
Definition rawrow {X:Set}(kv:RadixInteraction.cursor bytes):=node(B.sort RadixPorts.Single)[@word X(fst kv);word(snd kv)].
Lemma im_packet {X:Set}(g:unit->term B.symbol X)t:img g(R.single t)=rawrow t.
Proof. unfold R.single;rewrite im_node;cbn[map];now rewrite !im_word. Qed.
Definition affine_row {X:Set} x:term B.symbol X:=rename core(K.obj(RadixScatterNextAffinePorts.directory(Leaf x))).
Lemma affine_map x:B.render(R.Old(R.E.Main(R.E.Q.affine x)))=core(K.alu x).
Proof. destruct x;reflexivity. Qed.
Lemma im_affine {X:Set}(g:unit->term B.symbol X)x:img g(R.script x)=affine_row x.
Proof. unfold img,R.script,R.E.script,R.E.Q.script_leaf,affine_row,K.obj;rewrite <-!lit_term,!rename_twice.
 set(q:=RadixScatterNextAffinePorts.directory(Leaf x));change(sub_term g(rename(fun s=>B.render(R.Old(R.E.Main(R.E.Q.affine s))))(@material _ unit q))=rename(fun s=>core(K.alu s))(@material _ X q)).
 assert(J:forall Z:Set,forall (t:term RadixScatterNextAffinePorts.symbol Z),
  rename(fun s=>B.render(R.Old(R.E.Main(R.E.Q.affine s))))t=rename(fun s=>core(K.alu s))t).
 { intro Z;fix IH 1;intros[a|s ws];[reflexivity|cbn[rename];rewrite affine_map;f_equal;induction ws;cbn [map];auto;f_equal;auto]. }
 rewrite J,!lit_term,sub_material;reflexivity. Qed.
Definition slot_row {X:Set} bs:term B.symbol X:=node(core(K.Bundle RadixScatterNextPiecePairs.Slot))[word bs].
Lemma im_slot {X:Set}(g:unit->term B.symbol X) f a:img g(R.slot f a)=slot_row(RadixLevelGather.bits f(R.site a)).
Proof. unfold R.slot,R.child;rewrite im_node;cbn[map];now rewrite im_word. Qed.
Definition donor_list {X:Set} (o:term B.symbol X)f c vs:=map(img(fun _=>o))(map(R.src_packet f c)(V.ds f vs)).
Definition query_list {X:Set}(o:term B.symbol X)f h j ps:=map(img(fun _=>o))(R.probes(S j)f h 0 ps).
Definition slot_list {X:Set}(o:term B.symbol X)f ps:=map(img(fun _=>o))(map(R.slot f)ps).
Definition jobs_list {X:Set}(o:term B.symbol X)f c j ps:=map(img(fun _=>o))(R.programs(S j)f c ps).
Definition rest {X:Set}(ww:bytes)(r o:term B.symbol X):=B.bus B.Start[word ww;r;o].
Definition entry {X:Set} f j c vs ww(r o:term B.symbol X):=graft B.shared(fun _:unit=>rest ww r o)(V.initial j f c vs(var tt)).
Lemma unit_graph {S T:Set}(i:S->T)(g:graph S unit):graft i(fun _:unit=>var tt)g=place i g.
Proof. unfold graft;rewrite <-(graph_id(place i g))at 2;apply graph_ext;now intros []. Qed.
Definition measured {X:Set} f j c vs ww(r o:term B.symbol X):=let h:=V.height j c vs in let ps:=V.ps(S j)c vs in let g:=rest ww r o in
 B.banks f h(donor_list g f c vs)(slot_list g f ps)(query_list g f h j ps)(jobs_list g f c j ps)
 (word(RadixScatterNextSeams.mask(S j)f))(word(digits f(2^j)))(word(digits h(length ps)))(word(digits f c))g.
Theorem render_rows {X:Set} f j c vs ww(r o:term B.symbol X):j<f->Forall(fun v=>extent v<2^f)vs->S(length vs)<=2^f->A.count(S j)c vs<2^f->
 Forall(fun v=>Forall(fun p:piece=>fst p<2^f)v)vs->RadixScatterNextLinearTrace.line B.positive B.table(entry f j c vs ww r o)(V.charge j f c vs)(measured f j c vs ww r o).
Proof. intros J Fit N C Src;set(g:=rest ww r o);pose proof(@RadixScatterNextLinearTrace.install _ _ _ _ B.shared S.positive B.positive S.table B.table (fun _=>eq_refl)B.sh_hit(fun _:unit=>g)_ _ _
 (@V.generate unit j f c vs(var tt)J Fit N C Src))as F;change(RadixScatterNextLinearTrace.line B.positive B.table(entry f j c vs ww r o)(V.charge j f c vs)
 (graft B.shared(fun _:unit=>g)(V.result j f c vs(var tt))))in F.
 unfold V.result in F;rewrite unit_graph in F;unfold graft in F;rewrite place_twice in F.
 set(h:=V.height j c vs)in *;set(ps:=V.ps(S j)c vs)in *.
 change(RadixScatterNextLinearTrace.line B.positive B.table(entry f j c vs ww r o)(V.charge j f c vs)
 (equation(img(fun _=>g)(R.bus R.Banks[R.listing(map(R.src_packet f c)(V.ds f vs));R.listing(map(R.slot f)ps);R.listing(R.probes(S j)f h 0 ps);R.listing(R.programs(S j)f c ps);
   R.word(repeat true h);R.word(repeat true h);R.word(repeat true f);R.word(R.mask(S j)f);R.word(digits f(2^(S j-1)));R.word(digits h(length ps));R.word(digits f c)]))g))in F.
 unfold R.bus in F;rewrite im_node in F;cbn [map]in F;rewrite !im_word,!true_fuel,!im_list in F;replace(S j-1)with j in F by lia;exact F. Qed.
Lemma catalog_counts ts j:length(Y.level_parents ts j)=length(parents ts j).
Proof. rewrite <-Y.catalog_parents,length_map;reflexivity. Qed.
Lemma row_bound ts j:length(parents ts j)<=2+7*operands_size ts.
Proof. exact(atlas_level_budget ts(S j)). Qed.
Lemma dimensions q ts j:operands_size ts<=q->j<RadixCatalog.exponent ts->
 let f:=field_for_words q in let h:=home_width ts j in let vs:=padded_atlas ts in let cap:=length(catalog_bank ts) in let ps:=Y.level_parents ts j in
 j<f /\ Forall(fun v=>extent v<2^f)vs /\ S(length vs)<=2^f /\ A.count(S j)cap vs<2^f /\
 length(V.ds f vs)+2*length ps<=2^f /\ length ps<=2^h /\ 2*length ps<=2^S h.
Proof. intros Fit J f h vs cap ps;pose proof(@RadixScatterNextCatalogPlan.atlas_fields q ts Fit)as[B [G E]].
 change(S(length vs)<=2^f)in G;inversion E as[|? ? _ F];change(Forall(fun v=>extent v<2^f)vs)in F.
 pose proof(RadixScatterNextCatalogPlan.capacity q)as Max;fold f in Max.
 assert(L:length ps=length(parents ts j))by apply catalog_counts.
 pose proof(row_bound ts j)as Bound;pose proof(atlas_piece_budget ts)as Pcs;change(piece_count vs<=6*operands_size ts)in Pcs.
 pose proof(V.donor_count f vs)as D;pose proof(RadixLevelGather.home_space(parents ts j))as Homes;change(length(parents ts j)<2^h)in Homes.
 assert(Exp:RadixCatalog.exponent ts<=NetBits.exponent q)by(unfold RadixCatalog.exponent,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
 assert(Count:A.count(S j)cap vs=length ps)by(symmetry;apply V.parent_count).
 split;[unfold f,field_for_words;lia|];rewrite Nat.pow_succ_r';repeat split;try assumption;nia. Qed.
Definition cat_packets {X:Set} (o:term B.symbol X)f j h ts:=donor_list o f(length(catalog_bank ts))(padded_atlas ts)++query_list o f h j(Y.level_parents ts j).
Lemma rendered_packets {X:Set} (o:term B.symbol X) q j h ts:operands_size ts<=q->j<=RadixCatalog.exponent ts->
 let f:=field_for_words q in cat_packets o f j h ts=map(fun x=>rawrow(Y.private f x))(RadixScatterNextAllPieces.source f(S h)(catalog_bank ts)(padded_atlas ts)(2^j)(RadixScatterNextCatalogPlan.nominations ts j)).
Proof. intros Q J f;unfold cat_packets,donor_list,query_list;rewrite <-map_app.
 pose proof(@Y.remote_packets unit ts q j h Q J)as E;fold f in E;rewrite E,map_map;apply map_ext;intro x;apply im_packet. Qed.
Lemma rendered_programs {X:Set}(o:term B.symbol X)ts q j:let f:=field_for_words q in let c:=length(catalog_bank ts)in
 jobs_list o f c j(Y.level_parents ts j)=map affine_row(map(template f c(2^j))(RadixScatterNextCatalogPlan.nominations ts j)).
Proof. intros f c;unfold jobs_list,f,c;rewrite (@Y.remote_programs unit ts q j),!map_map;apply map_ext;intro;apply im_affine. Qed.
Lemma rendered_slots {X:Set}(o:term B.symbol X)ts q j:let f:=field_for_words q in
 slot_list o f(Y.level_parents ts j)=map slot_row(map(RadixLevelGather.bits f)(parents ts j)).
Proof. intro f;unfold slot_list,f;rewrite <- (@Y.destinations ts q j),!map_map;apply map_ext;intro;apply im_slot. Qed.
Definition packet_graph {X:Set} f t:=rename core(rename K.sort(@RadixPorts.tree X(rmap(Y.private f)t))).
Definition parent_graph {X:Set} t:term B.symbol X:=rename core(RadixScatterNextPieceProgram.obj(RadixScatterNextPiecePairs.directory t)).
Definition affine_graph {X:Set} t:term B.symbol X:=rename core(K.obj(RadixScatterNextAffinePorts.directory t)).
Lemma packet_tree {X:Set}f t:@B.tree X P.Packet(rmap(fun x=>rawrow(Y.private f x))t)=packet_graph f t.
Proof. induction t as[x|l L r H];[unfold packet_graph;destruct(Y.private f x)as[k v]eqn:E;cbn[rmap];rewrite E;unfold rawrow;rewrite !rename_twice;reflexivity|].
 change(@B.cell X(B.tree P.Packet(rmap(fun x=>rawrow(Y.private f x))l))(B.tree P.Packet(rmap(fun x=>rawrow(Y.private f x))r))=B.cell(packet_graph f l)(packet_graph f r));now rewrite L,H. Qed.
Lemma slot_word {X:Set} bs:rename core(@RadixScatterNextPieceProgram.obj X(RadixScatterNextPiecePairs.word bs))=word bs.
Proof. rewrite RadixScatterNextPieceProgram.word_sort,rename_twice;reflexivity. Qed.
Lemma parent_tree {X:Set}t:@B.tree X P.ParentProgram(rmap slot_row t)=parent_graph t.
Proof. induction t as[x|l L r H];[change(@slot_row X x=node(core(K.Bundle RadixScatterNextPiecePairs.Slot))[rename core(RadixScatterNextPieceProgram.obj(RadixScatterNextPiecePairs.word x))]);now rewrite slot_word|].
 change(@B.pc X(P.Branch P.ParentProgram)[B.tree P.ParentProgram(rmap slot_row l);B.tree P.ParentProgram(rmap slot_row r)]=B.pc(P.Branch P.ParentProgram)[parent_graph l;parent_graph r]);now rewrite L,H. Qed.
Lemma affine_tree {X:Set}t:@B.tree X P.IntervalProgram(rmap affine_row t)=affine_graph t.
Proof. induction t as[x|l L r H];[reflexivity|].
 change(@B.pc X(P.Branch P.IntervalProgram)[B.tree P.IntervalProgram(rmap affine_row l);B.tree P.IntervalProgram(rmap affine_row r)]=B.pc(P.Branch P.IntervalProgram)[affine_graph l;affine_graph r]);now rewrite L,H. Qed.
Definition reserve {X:Set} f h j c k ww pkt par ds(r o:term B.symbol X):=equation(B.bus B.Packed[pkt;par;ds;B.fuel f;B.fuel h;B.fuel(S h)])
 (B.after(word(RadixScatterNextSeams.mask(S j)f))(word(digits f(2^j)))(word(digits h k))(word(digits f c))(word ww)r o).
Definition pack_charge {X:Set} (g:term B.symbol X) f h j c vs ps:=B.charge h f(donor_list g f c vs)(query_list g f h j ps)(slot_list g f ps)(jobs_list g f c j ps).
Theorem catalog_banks {X:Set} q ts j ww(r o:term B.symbol X)input par dir:operands_size ts<=q->j<RadixCatalog.exponent ts->
 let f:=field_for_words q in let h:=home_width ts j in let vs:=padded_atlas ts in let c:=length(catalog_bank ts)in let ps:=Y.level_parents ts j in let ss:=RadixScatterNextCatalogPlan.nominations ts j in
 input_bank f(S h)(catalog_bank ts)vs(2^j)ss=Some input->static_bank f(S h)c(2^j)ss=Some dir->RadixScatterNextCatalogPlan.parent_bank ts j q=Some par->
 RadixScatterNextLinearTrace.line B.positive B.table(entry f j c vs ww r o)(V.charge j f c vs+pack_charge(rest ww r o)f h j c vs ps)
 (reserve f h j c(length ps)ww(packet_graph f input)(parent_graph par)(affine_graph dir)r o).
Proof. intros Fit J f h vs c ps ss In D P0;destruct(@dimensions q ts j Fit J)as[Small[E[N[Count[Both[Sites Children]]]]]];fold f h vs c ps in Small,E,N,Count,Both,Sites,Children.
 set(g:=rest ww r o);eapply RadixScatterNextLinearTrace.join;[apply render_rows;try assumption;apply (@Y.catalog_sources ts q Fit)|].
 unfold measured;change(V.height j c vs)with(V.height j(length(catalog_bank ts))(padded_atlas ts));rewrite Y.catalog_height;fold h ps g.
 set(ds:=donor_list g f c vs);set(qs:=query_list g f h j ps);set(sl:=slot_list g f ps);set(jobs:=jobs_list g f c j ps).
 assert(U:ds++qs=map(fun x=>rawrow(Y.private f x))(RadixScatterNextAllPieces.source f(S h)(catalog_bank ts)vs(2^j)ss))by(apply rendered_packets;lia).
 assert(SL:sl=map slot_row(map(RadixLevelGather.bits f)(parents ts j)))by(apply rendered_slots).
 assert(Aff:jobs=map affine_row(map(template f c(2^j))ss))by(apply rendered_programs).
 assert(Qfit:length(ds++qs)<=2^f).
 { unfold ds,qs,donor_list,query_list;rewrite length_app,!length_map,Y.probes_count;exact Both. }
 assert(Sfit:length sl<=2^h)by(unfold sl,slot_list;now rewrite !length_map).
 assert(Afit:length jobs<=2^S h)by(unfold jobs,jobs_list;now rewrite length_map,Y.programs_count).
 set(src:=RadixScatterNextAllPieces.source f(S h)(catalog_bank ts)vs(2^j)ss)in *;set(wwd:=Nat.log2_up(S(length src)))in *.
 assert(SrcFit:length src<=2^f)by(rewrite U,length_map in Qfit;exact Qfit).
 assert(Pa:pack_rows f(ds++qs)=Some(rmap(fun x=>rawrow(Y.private f x))input)).
 { rewrite U,pack_map by assumption;rewrite (@Y.same_pack _ f wwd src SrcFit)by(unfold wwd;apply Nat.lt_le_incl,RadixLevelGather.home_space);change(pack_rows wwd src=Some input)in In;now rewrite In. }
 assert(Ps:pack_rows h sl=Some(rmap slot_row par)).
 { rewrite SL,pack_map by(rewrite length_map;unfold ps in Sites;rewrite catalog_counts in Sites;exact Sites);unfold RadixScatterNextCatalogPlan.parent_bank in P0;fold h f in P0;now rewrite P0. }
 assert(Pj:pack_rows(S h)jobs=Some(rmap affine_row dir)).
 { assert(OK:length(map(template f c(2^j))ss)<=2^S h)by(rewrite Aff,length_map in Afit;exact Afit);rewrite Aff,pack_map by exact OK;unfold static_bank in D;now rewrite D. }
 pose proof(@B.pack_banks X f h ds sl qs jobs(word(RadixScatterNextSeams.mask(S j)f))(word(digits f(2^j)))(word(digits h(length ps)))(word(digits f c))(word ww)r o _ _ _ Qfit Sfit Afit Pa Ps Pj)as F;
 unfold B.result in F;rewrite packet_tree,parent_tree,affine_tree in F;exact F. Qed.
Print Assumptions catalog_banks.

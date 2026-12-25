From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextMaster RadixReplyTraversal RadixOpenPorts RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixScatterNext RadixPorts RadixDriveRules RadixLevelHost RadixLevelDriver RadixStoredLevel RadixLevelGather RadixCatalogCost RadixCatalog RadixScatterNextInputs RadixGatherPairHost RadixInstalledRank RadixInstalledKeys RadixScatterPairPorts RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C:=D.C.
Definition ext {S:Set}(i:RadixPorts.symbol->S)s:=match s with C.Sort a=>i a|C.Ctl _=>i RadixPorts.EndKey end.
Definition obj {S X:Set}(i:RadixPorts.symbol->S)t:term S X:=C.object(ext i)t.
Lemma obj_word {S X:Set}(i:RadixPorts.symbol->S)bs:@obj _ X i(C.Word bs)=rename i(RadixPorts.bits bs).
Proof. apply C.object_bit. Qed.
Lemma obj_atlas {S X:Set}(i:RadixPorts.symbol->S)f vs:@obj _ X i(C.atlas_form f vs)=rename i(atlas_wire f vs).
Proof. apply C.atlas_rep. Qed.
Lemma sub_obj {S X Y:Set}(i:RadixPorts.symbol->S)t(k:X->term S Y):sub_term k(obj i t)=obj i t. Proof. apply sub_material. Qed.
Lemma sub_word {S X Y:Set}(i:RadixPorts.symbol->S)bs(k:X->term S Y):sub_term k(rename i(RadixPorts.bits bs))=rename i(RadixPorts.bits bs).
Proof. rewrite <-!obj_word;apply sub_obj. Qed.
Lemma sub_atlas {S X Y:Set}(i:RadixPorts.symbol->S)f vs(k:X->term S Y):sub_term k(rename i(atlas_wire f vs))=rename i(atlas_wire f vs).
Proof. rewrite <-!obj_atlas;apply sub_obj. Qed.
Definition raw {X:Set} f vs:term symbol X:=rename sort(atlas_wire f vs).
Definition source {X:Set} f n vs ww:term symbol X:=pair(raw f vs)(pair(word(digits f n))(word ww)).
Definition row {X:Set} f n vs ww j:term symbol X:=pair(source f n vs ww)(word(D.mask(S j)f)).
Lemma sub_source {X Y:Set}(k:X->term symbol Y)f n vs ww:sub_term k(source f n vs ww)=source f n vs ww.
Proof. unfold source,pair,raw,word;cbn [sub_term map];rewrite sub_atlas,!sub_word;reflexivity. Qed.
Lemma sub_row {X Y:Set}(k:X->term symbol Y)f n vs ww j:sub_term k(row f n vs ww j)=row f n vs ww j.
Proof. unfold row,pair;cbn [sub_term map];rewrite sub_source;unfold word;rewrite sub_word;reflexivity. Qed.
Lemma names_word {S X:Set}(i:RadixPorts.symbol->S)bs:names(rename i(@RadixPorts.bits X bs))=[].
Proof. rewrite <-obj_word;apply names_material. Qed.
Lemma names_raw {X:Set}f vs:names(@raw X f vs)=[]. Proof. unfold raw;rewrite <-obj_atlas;apply names_material. Qed.
Lemma names_source {X:Set}f n vs ww:names(@source X f n vs ww)=[].
Proof. unfold source,pair;cbn [names flat_map];rewrite names_raw;unfold word;rewrite !names_word;reflexivity. Qed.
Lemma names_row {X:Set}f n vs ww j:names(@row X f n vs ww j)=[].
Proof. unfold row,pair;cbn [names flat_map];rewrite names_source;unfold word;rewrite names_word;reflexivity. Qed.
Lemma shape_obj {X:Set}t:term_arity arity(@obj _ X sort t)=true.
Proof. induction t as[bs|b u U y Y].
 - rewrite obj_word;induction bs;[reflexivity|change((true && (term_arity arity(rename sort(@RadixPorts.bits X bs)) && true))=true);rewrite IHbs;reflexivity].
 - destruct b;change((true && (term_arity arity(@obj _ X sort u) && (term_arity arity(@obj _ X sort y) && true)))=true);rewrite U,Y;reflexivity. Qed.
Lemma start_legal {X:Set} f n vs ww j:NetPortDiscipline.legal arity(equation(@row (option X) f n vs ww j)(c Leaf1[var None])).
Proof. split;[exact I|];unfold row,source,pair,raw,word;rewrite <-obj_atlas,<-!obj_word;cbn [graph_arity term_arity length forallb];rewrite !shape_obj;reflexivity. Qed.
Lemma start_names {X:Set} f n vs ww j:free_names(equation(@row (option X)f n vs ww j)(c Leaf1[var None]))=[None].
Proof. cbn [free_names];rewrite names_row;reflexivity. Qed.
Definition oldL s:=Old(D.Old s).
Definition stopper {X:Set}:term RadixLevelHost.symbol X:=node(RadixLevelHost.Drive RadixDriveRules.Stop)[].
Definition image_ {S T X Y:Set}(i:S->T)(k:X->term T Y)(t:term S X):=sub_term k(rename i t).
Lemma image_node {S T X Y:Set}(i:S->T)(k:X->term T Y)s ts:image_ i k(node s ts)=node(i s)(map(image_ i k)ts).
Proof. unfold image_;cbn[rename sub_term];rewrite map_map;reflexivity. Qed.
Lemma image_word {S T X Y:Set}(i:S->T)(j:RadixPorts.symbol->S)(k:X->term T Y)bs:image_ i k(rename j(RadixPorts.bits bs))=rename(fun s=>i(j s))(RadixPorts.bits bs).
Proof. unfold image_;rewrite rename_twice;apply sub_word. Qed.
Lemma image_atlas {S T X Y:Set}(i:S->T)(j:RadixPorts.symbol->S)(k:X->term T Y)f vs:image_ i k(rename j(atlas_wire f vs))=rename(fun s=>i(j s))(atlas_wire f vs).
Proof. unfold image_;rewrite rename_twice;apply sub_atlas. Qed.
Lemma seed_raw {X:Set} ts j f ww(o:term RadixLevelHost.symbol X):
 place oldL(I.entry ts j f ww stopper o)=seed(raw f(RadixCatalog.padded_atlas ts))(word(D.mask(S j)f))(word(digits f(length(RadixCatalog.catalog_bank ts))))(word ww)(rename native o).
Proof.
 unfold I.entry,I.R.entry,I.V.initial,A.start;set(g:=fun _:unit=>node(D.S.render(R.Cmd R.Start))[var tt]).
 set(k:=fun _:unit=>I.R.rest ww(rename I.native stopper)(rename I.native o)).
 lazymatch goal with |- _ = ?rhs => change(place oldL(place L.Old(graft B.shared k(graft D.S.atlas g
 (equation(A.word(digits f(length(RadixCatalog.catalog_bank ts))))(A.enc(A.E.Seed true true)[A.bus A.Begin[A.rawterm f(RadixCatalog.padded_atlas ts);A.word(D.mask(S j)f);var tt]])))))=rhs)end.
 unfold A.word,A.enc,A.bus,A.rawterm;unfold graft at 2;cbn [place sub_graph rename sub_term map];rewrite !rename_twice,sub_atlas,!sub_word.
 unfold g,graft;cbn [place sub_graph rename sub_term map];rewrite !rename_twice,sub_atlas,!sub_word.
 unfold k,raw,word,seed,I.R.rest,B.bus,I.R.word,stopper;cbn [place rename map].
 rewrite !rename_twice;reflexivity. Qed.
Definition asks {X:Set} b:term symbol X:=rename native(rename RadixLevelHost.next(material(RadixScatterNext.asks(RadixLevelDriver.queries b)))).
Definition fields {X:Set} aw rw b:term symbol X:=rename native(match RadixScatterPairPorts.indexed(RadixLevelDriver.home b)(map snd(RadixLevelDriver.requests b))with
 |Some d=>RadixLevelDriver.field_tail aw rw(RadixLevelDriver.home b)d|None=>node(RadixLevelHost.Drive RadixDriveRules.Empty)[] end).
Definition stop {X:Set}:term symbol X:=node(drive RadixDriveRules.Stop)[].
Definition more {X:Set}aw rw b(o:term symbol X):=node(drive RadixDriveRules.More)[asks b;fields aw rw b;o].
Definition cell {X:Set}aw rw b:term symbol X:=more aw rw b stop.
Lemma unpack_inst {X:Set} aw rw b(o:term RadixLevelHost.symbol X):rename native(RadixLevelDriver.instruction aw rw b o)=more aw rw b(rename native o).
Proof. reflexivity. Qed.
Lemma sub_cn {S X Y:Set}(k:X->term S Y)(i:RadixPorts.symbol->S)n:sub_term k(rename i(RadixPorts.counter n))=rename i(RadixPorts.counter n).
Proof. induction n;[reflexivity|cbn [RadixPorts.counter rename sub_term map];now rewrite IHn]. Qed.
Lemma sub_asks {X Y:Set}(k:X->term symbol Y)b:sub_term k(asks b)=asks b.
Proof. unfold asks;rewrite !lit_term,sub_material;reflexivity. Qed.
Lemma sub_fields {X Y:Set}(k:X->term symbol Y)aw rw b:sub_term k(fields aw rw b)=fields aw rw b.
Proof. unfold fields;destruct(RadixScatterPairPorts.indexed _ _);[|reflexivity];unfold RadixLevelDriver.field_tail,RadixLevelDriver.field_head,RadixLevelDriver.commands,RadixGatherPairHost.copied,RadixGatherPairHost.obj,RadixInstalledKeys.counter,RadixInstalledRank.counter.
 cbn [rename sub_term map];rewrite !rename_twice,!lit_term,!sub_material,!sub_cn;reflexivity. Qed.
Lemma sub_cell {X Y:Set}(k:X->term symbol Y)aw rw b:sub_term k(cell aw rw b)=cell aw rw b.
Proof. unfold cell,more;cbn [sub_term map];now rewrite sub_asks,sub_fields. Qed.
Lemma names_cell {X:Set}aw rw b:names(@cell X aw rw b)=[].
Proof. set(k:=fun v:Empty_set=>match v return term symbol X with end).
 rewrite <-(@sub_cell Empty_set X k aw rw b),wires_sub;destruct(names(@cell Empty_set aw rw b));[reflexivity|destruct e]. Qed.
(** Bound a job independently of the other jobs. No synchronization
    clock is needed to obtain the span bound. *)
Definition span q w := (280*100)*((q+1)*NetBits.exponent q)+w+5.
Lemma lift_old {X:Set}(g z:graph L.symbol X)d w:
 RadixScatterNextParallel.trail L.positive L.table g d w z->
 RadixScatterNextParallel.trail positive table(place oldL g)d w(place oldL z).
Proof. apply (@RadixGuarded.lift _ _ oldL L.positive positive L.table table (fun _=>eq_refl)).
 intros p n;change(option_map(place Old)(option_map(place D.Old)(L.table p n))=option_map(place oldL)(L.table p n)).
 destruct(L.table p n);[cbn;rewrite place_twice;reflexivity|reflexivity]. Qed.
Theorem run_job {X:Set} b q ts j ww:0<b->RadixCatalog.operands_size ts<=q->j<RadixCatalog.exponent ts->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits b q in let aw:=RadixLevelGather.aw f in let n:=length(RadixCatalog.catalog_bank ts) in let vs:=RadixCatalog.padded_atlas ts in
 exists d w,RadixScatterNextParallel.trail positive table(equation(@row (option X) f n vs ww j)(c Leaf1[var None]))d w(equation(cell aw rw(RadixStoredLevel.batch ts j f))(var None)) /\ d<=span q(length ww) /\ w<=3+I.level_charge ts q j(length ww).
Proof. intros B0 Fit J WW f rw aw n vs.
 destruct(@I.instruction (option X) b q ts j ww stopper(var None) B0 Fit J WW)as[d[w[Run[Dt Wt]]]].
 pose proof(lift_old Run)as R0;rewrite seed_raw in R0;rewrite place_twice in R0.
 change(RadixScatterNextParallel.trail positive table(seed(raw f vs)(word(D.mask(S j)f))(word(digits f n))(word ww)(var (@None X)))d w(equation(cell aw rw(RadixStoredLevel.batch ts j f))(var (@None X))))in R0.
 exists(1+(1+(1+d))),(1+(1+(1+w)));split.
 - eapply RadixScatterNextParallel.step_closed with(w:=1)(h:=equation(source f n vs ww)(c Leaf2[word(D.mask(S j)f);var None]));[apply RadixScatterNextParallel.firing;reflexivity|].
   eapply RadixScatterNextParallel.step_closed with(w:=1)(h:=equation(pair(word(digits f n))(word ww))(c Leaf3[raw f vs;word(D.mask(S j)f);var None]));[apply RadixScatterNextParallel.firing;reflexivity|].
   eapply RadixScatterNextParallel.step_closed with(w:=1);[apply RadixScatterNextParallel.firing;reflexivity|exact R0].
 - pose proof(@I.prep_bound_ok (option X) ts q j ww stopper(var None)Fit J)as Pre;pose proof(@I.prep_one ts q j(length ww)Fit)as Cost;pose proof(@I.span_one ts q j Fit)as Span.
   split;[unfold span;lia|unfold I.level_charge;lia]. Qed.
Print Assumptions run_job.

From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetWords NetBits NetFrontRates PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft
 RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixOperandWidth.
From PTSrk.ExplicitPTS.research Require RadixOperandClasses RadixOperandClassHost RadixOperandTokenFlow RadixInternBank RadixInternKeys RadixCatalogCost RadixCatalog RadixScatterNextOpen RadixBackendWire RadixOperandForest RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma relocated p n g:Rel.table p n=Some g->table(data p)(data n)=Some(place data g).
Proof.
 intro A;assert(I0:I.table(I.Old p)(I.Old n)=Some(place I.Old g))by(change(option_map(place I.Old)(Rel.table p n)=Some(place I.Old g));now rewrite A).
 assert(Q:RadixOperandTokenHost.Q.table(RadixOperandTokenHost.Q.data p)(RadixOperandTokenHost.Q.data n)=Some(place RadixOperandTokenHost.Q.data g)).
 { unfold RadixOperandTokenHost.Q.data;rewrite RadixOperandTokenHost.Q.embedded_old,I0;cbn [option_map];now rewrite place_twice. }
 pose proof(RadixOperandTokenHost.core_hit _ _ Q)as H0;unfold RadixOperandTokenFlow.data;rewrite place_twice in H0.
 pose proof(RadixOperandClassHost.input_hit _ _ H0)as H1;rewrite place_twice in H1.
 unfold data,old,RadixOperandTokenFlow.data;rewrite inherited,H1;cbn [option_map];now rewrite place_twice.
Qed.
Lemma lift {X A D:Set}(i:X->label)(f:A->term label D)(a:X->bool)(t:X->X->option(graph@{Set Set Set Set} X nat)):
 (forall s,pos(i s)=a s)->(forall p n g,t p n=Some g->table(i p)(i n)=Some(place i g))->
 forall g u d b,RadixBackendWire.path a t g d b u->RadixBackendWire.path pos table(graft i f g)d b(graft i f u).
Proof. intros Z Rows g u d b Run;induction Run as[g|g mid v n w h Hit Run IH].
 - apply RadixBackendWire.idle.
 - eapply RadixBackendWire.step;[|exact IH];destruct Hit as[l r rhs X0];apply RadixBackendWire.firing.
   exact(@RadixScatterNextOpen.graft_hit _ _ i a pos t table Z Rows A D f _ _ _ X0).
Qed.
Definition raw(t:NetWords.tree):=graft data(fun _:unit=>c Begin[var tt])(@Rel.bank unit false t(var tt)).
Definition reject:=equation(node e[])(@var label unit tt).
Definition bits_bound w ws:Forall(fun x:list bool=>length x=w)ws->Forall(fun x=>x<2^w)(map number ws).
Proof. rewrite Forall_map;apply Forall_impl;intros x H;rewrite <-H;apply word_range. Qed.
Lemma node_count xs lib:CompactRecords.parse xs=Some lib->CompactRecords.nodes(CompactRecords.library_node lib)=length xs.
Proof. intro P;pose proof(f_equal (@length _) (@CompactRecords.parse_spells xs lib P))as H.
 rewrite length_map,CompactRecords.spelled_length in H;cbn [length]in H;lia. Qed.
Lemma actual_width w ws lib:CompactRecords.parse(records(map number ws))=Some lib->Forall(fun x:list bool=>length x=w)ws->
 Forall(fun z=>PRAMNames.token_word z<2^(S(S(S(S(S w))))))(RadixInternBank.source(RadixOperandClasses.forest lib)).
Proof. intros P L;pose proof(@RadixCatalogCost.catalog_labels_fit _ _ w P (@payloads_fit(map number ws)w(@bits_bound w ws L)))as H0.
 unfold RadixCatalog.catalog_bank in H0;rewrite Forall_map in H0;rewrite RadixOperandClasses.bank_text;eapply Forall_impl;[|exact H0].
 intros z M;eapply Nat.lt_le_trans;[exact M|apply Nat.pow_le_mono_r;lia]. Qed.
Lemma text_size lib:length(RadixInternBank.source(RadixOperandClasses.forest lib))=S(RadixCatalog.operands_size(RadixOperands.file_operands lib)).
Proof. rewrite RadixOperandClasses.bank_text;unfold RadixCatalog.catalog_text;rewrite length_app,RadixCatalog.flat_prefix_length;cbn;lia. Qed.
Lemma source_ground {A D:Set}(f:A->term label D)t:sub_term f(rename data(@Rel.source A t))=rename data(@Rel.source D t).
Proof. unfold Rel.source;induction t;cbn [PRAMPortData.datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition marks:=@rename _ _ RadixOperandTokenFlow.data unit (Rel.marks 0).
Definition bank t:=@rename _ _ RadixOperandTokenFlow.data unit (Rel.source t).
Definition verified w ws t(g:graph label unit):=
 if RadixBackendScope.accepted false ws then exists lib pt m rs rr ids,
  CompactRecords.parse(records(map number ws))=Some lib /\ T.represents pt(CompactRecords.library_node lib) /\
  let f:=S(S(S(S(S w)))) in let ts:=RadixOperandClasses.forest lib in let xs:=flat_map RadixInternBank.roots ts in
  RadixInternKeys.valid f m rs /\ Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
  Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)xs)ids /\
  (forall i j x y a b,nth_error xs i=Some x->nth_error xs j=Some y->nth_error ids i=Some a->nth_error ids j=Some b->(a=b <->x=y)) /\
  g=place Old(RadixOperandClasses.exit_ m rr ids(RadixOperandClasses.hold false(rename RadixOperandTokenFlow.syntax pt)marks(bank t)(var tt)))
 else g=reject.
Lemma raw_cost w q M N d d' c:
 M<=q->N<=q+1->d<=667*(q+1)*(w+1)->
 d'<=5*((w+2)*M)+(9*(S(S(S w)))+17)*M+3*(S(S(S w)))+10+
 (28*(S(S(S(S(S w)))))+36)*N+3*(S(S(S(S(S w)))))+12->c=1+(1+((1+2*w)+1))->
 d+(c+d')<=1000*(q+1)*(w+5).
Proof. intros M0 N0 D E ->;nia. Qed.
Theorem compact_bank w ws t:let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos table(raw t)d d g /\ verified w ws t g /\ d<=1000*(q+1)*(w+5).
Proof.
 intros q h Q Width Rg E;destruct(@Rel.connected_relocation_width unit false w ws t(var tt)Q Width Rg E)
 as[g[d[Run[Out D]]]];fold q in D.
 pose proof(@lift _ _ _ data(fun _:unit=>c Begin[var tt])Rel.pos Rel.table(fun _=>eq_refl)relocated _ _ _ _ Run)as Parser.
 fold(raw t)in Parser;unfold Rel.width_outcome in Out;unfold verified;destruct(RadixBackendScope.accepted false ws)eqn:OK.
 - destruct Out as[x[pt[n[Ex[Rep[Fit ->]]]]]];destruct Ex as[lib[Parse[-> ->]]].
   destruct(@RadixOperandForest.complete _ _ _ Rep)as[a[Pt _]].
   change(RadixBackendWire.path pos table(raw t)d d(equation(node(ready false)[sub_term(fun _:unit=>c Begin[var tt])(rename data(rename Rel.Old pt));
   sub_term(fun _:unit=>c Begin[var tt])(rename data(Rel.marks 0));sub_term(fun _:unit=>c Begin[var tt])(rename data(Rel.source t))])(c Begin[var tt])))in Parser.
   rewrite rename_twice,source_ground in Parser.
   assert(Syn:sub_term(fun _:unit=>c Begin[var tt])(rename(fun x=>data(Rel.Old x))pt)=rename from_syntax pt)by(rewrite Pt;apply RadixOperandTokenHost.Q.ground).
   rewrite Syn in Parser;assert(BankEq:rename data(@Rel.source unit t)=rename Old(rename RadixOperandClassHost.Input(bank t)))by(unfold bank;rewrite !rename_twice;reflexivity).
   rewrite BankEq in Parser;change(RadixBackendWire.path pos table(raw t)d d(initial false pt(rename Old(rename RadixOperandClassHost.Input marks))(rename Old(rename RadixOperandClassHost.Input(bank t)))(var tt)))in Parser.
   pose proof(@width unit false pt _ w(rename Old(rename RadixOperandClassHost.Input marks))(rename Old(rename RadixOperandClassHost.Input(bank t)))(var tt)Rep Fit)as Init.
   set(M:=CompactRecords.nodes(CompactRecords.library_node lib)).
   assert(M0:M<=q)by(unfold M;rewrite(@node_count _ _ Parse);apply Rel.word_bound).
   assert(WFit:M<2^(S(S(S w))))by(eapply Nat.le_lt_trans;[exact M0|];eapply Nat.lt_le_trans;[exact Q|apply Nat.pow_le_mono_r;lia]).
   set(N:=length(RadixInternBank.source(RadixOperandClasses.forest lib))).
   assert(N0:N<=q+1).
   { unfold N;rewrite text_size;pose proof(RadixOperands.file_operand_budget lib).
     pose proof(@CompactRecords.parse_storage _ _ Parse);pose proof(Rel.word_bound ws)as WB;change(length(records(map number ws))<=q)in WB;lia. }
   assert(Space:N<2^(S(S(S(S(S w))))))by(pose proof(Nat.pow_nonzero 2 w ltac:(lia));cbn [Nat.pow];lia).
   destruct(@RadixOperandClasses.classes unit false pt lib marks(bank t)(var tt)w(S(S(S w)))Rep Fit ltac:(lia) WFit Space (@actual_width w ws lib Parse Width))
    as(m & rs & rr & ids & d' & Good & Roots & All & Eq & End & C).
   pose proof(@RadixBackendWire.transferred _ _ _ _ Old (@var label unit) RadixOperandClassHost.pos pos RadixOperandClassHost.table table(fun _=>eq_refl)inherited _ _ _ _ End)as Names.
   unfold graft in Names;rewrite !RAMPortAlgebra.graph_id in Names.
   assert(Start:place Old(place RadixOperandClassHost.Input(RadixOperandTokenFlow.entry false pt marks(bank t)(var tt)(S(S(S w)))))=
    parsed false pt(rename Old(rename RadixOperandClassHost.Input marks))(rename Old(rename RadixOperandClassHost.Input(bank t)))(var tt)(S(S(S w)))).
   { unfold parsed,RadixOperandTokenFlow.entry;cbn [place rename map];unfold RadixOperandWidth.field,RadixOperandClasses.src;rewrite !rename_twice;reflexivity. }
   rewrite Start in Names.
   exists(place Old(RadixOperandClasses.exit_ m rr ids(RadixOperandClasses.hold false(rename RadixOperandTokenFlow.syntax pt)marks(bank t)(var tt)))),(d+(1+(1+((1+2*w)+1))+d')).
   split;[eapply RadixBackendWire.link;[exact Parser|];eapply RadixBackendWire.link;[exact Init|exact Names]|];split.
   + exists lib,pt,m,rs,rr,ids;repeat first[assumption|split];reflexivity.
   + eapply (@raw_cost w q M N);try(eassumption||reflexivity);pose proof(@T.storage_exact unit pt _ Rep w Fit)as Size;fold M in Size.
     rewrite Size in C;exact C.
 - subst g;exists reject,(d+1);split;[eapply RadixBackendWire.link;[exact Parser|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|split;[reflexivity|nia]].
Qed.
Print Assumptions compact_bank.

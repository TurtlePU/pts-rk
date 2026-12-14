From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactRecords RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents RadixOperandTokenHost.
From PTSrk.ExplicitPTS.research Require RadixOperandTokenSafe RadixOperands RadixCatalog.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Bounds:=RadixOperandTokenSafe. Module B:=RadixBackendRelocate.
Definition syntax s:=Core(Q.syntax s).
Definition data s:=Core(Q.data s).
Definition bytes {A:Set} bs:term label A:=rename fromM(M.bytes bs).
Definition tape {A:Set} es:term label A:=rename fromM(M.tape es).
Definition picked_rows {A:Set} ps:term label A:=rename Core(Q.forest ps).
Definition word_bank {A:Set} w ts:term label A:=rename fromM(M.output w ts(M.c M.Nil[])).
Definition archive {A:Set} m(pt h bank o:term label A):=node(New(Archive m))[pt;h;bank;o].
Definition entry {A:Set} m pt(h bank o:term label A) w:=equation(node(data(B.New(B.Ready m)))[rename syntax pt;h;bank])
 (node(Core(Q.Local Q.Start))[node(New Config)[bytes(digits w 0);o]]).
Definition processor {A:Set} w m pt(h bank o:term label A):=node(Core(Q.Local(Q.Saved m)))[rename syntax pt;h;bank;node(New Config)[bytes(digits w 0);o]].
Lemma wordE {U A:Set}(j:P.symbol->U)bs:forall {B0:Set}(f:A->term U B0),sub_term f(rename j(P.word bs))=rename j(P.word bs).
Proof. induction bs;intros;[reflexivity|];cbn [P.word rename sub_term map];rewrite IHbs;reflexivity. Qed.
Lemma treeE {U A B0:Set}(j:P.symbol->U)(f:A->term U B0)x:sub_term f(rename j(P.tree x))=rename j(P.tree x).
Proof. induction x;cbn [P.tree rename sub_term map];rewrite !wordE,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma pick_base {A:Set} ps:picked_rows ps=rename base(P.saved ps(@P.ctl A P.Nil[])).
Proof. unfold picked_rows,Q.forest,I.forest;rewrite !rename_twice;reflexivity. Qed.
Lemma pick_ground {A B0:Set}(f:A->term label B0)ps:sub_term f(picked_rows ps)=picked_rows ps.
Proof. rewrite !pick_base;induction ps as [|[b x]ps IH];cbn [P.saved P.ctl rename sub_term map];rewrite ?IH,?treeE;reflexivity. Qed.
Lemma share {A:Set} x m(h bank o:term label A) w:exists d,W.path pos table(entry m(drawing x)h bank o w)d d
 (equation(picked_rows(choose File x []))(processor w m(drawing x)h bank o)) /\ d<=5*agents(@drawing A x)+2.
Proof.
 set(o':=node(New Config)[bytes(digits w 0);o]);destruct(@Q.shared_ast (term label A)x m(var h)(var bank)(var o'))as [d [R Fit]].
 pose proof(@transfer _ _ _ Core(fun v=>v)Q.pos Q.table(fun _=>eq_refl)core_hit _ _ _ _ R)as H;unfold graft in H;
 cbn [place Q.hold sub_graph rename sub_term map]in H;rewrite rename_twice in H;change(fun v=>Core(Q.syntax v))with syntax in H.
 rewrite !Q.ground in H;change(sub_term(fun v:term label A=>v)(rename Core(Q.forest(choose File x []))))with(sub_term(fun v:term label A=>v)(picked_rows(choose File x [])))in H;
 rewrite pick_ground in H;exists d;split;[exact H|].
 assert(G:agents(@drawing (term label A) x)=agents(@drawing A x)).
 { clear;induction x;cbn [drawing T.make agents map fold_right];rewrite !T.word_agents,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. }
 lia.
Qed.
Lemma raw_word bs {A:Set}:rename base(@P.word A bs)=bytes bs.
Proof. induction bs;[reflexivity|];change(@node label A (base(P.Bit a))[rename base(P.word bs)]=node(fromX(X.Bit a))[bytes bs]);now rewrite IHbs. Qed.
Lemma word_ground {A B0:Set}(f:A->term label B0)bs:sub_term f(bytes bs)=bytes bs.
Proof. rewrite <-!raw_word;apply wordE. Qed.
Lemma tape_ground {A B0:Set}(f:A->term label B0)es:sub_term f(tape es)=tape es.
Proof. induction es as [|[k p|b]es IH];unfold tape in *;cbn [M.tape M.c rename sub_term map];rewrite ?IH;try reflexivity.
 change(sub_term f(rename fromM(M.bytes p)))with(sub_term f(bytes p));rewrite word_ground;reflexivity. Qed.
Lemma tape_events {A B0:Set}(f:A->term label B0)es:sub_term f(rename fromE(E.tape es(E.c E.EndEvents[])))=tape es.
Proof. induction es as [|[k p|b]es IH];[reflexivity| |];unfold E.tape in *;cbn [fold_right E.c rename sub_term map];
 rewrite IH;[rewrite rename_twice;change(fun z=>fromE(E.Keep z))with base;rewrite wordE,raw_word|];reflexivity. Qed.
Definition events {A:Set} es(o:term label A):=equation(tape es)o.
Lemma event_path {A:Set} ps(o:term label A):Forall(fun p=>E.regular(snd p))ps->
 W.path pos table(equation(picked_rows ps)(node(Visit E.Scan)[node(Eval M.EndEvents)[];o]))(E.fees ps)(E.fees ps)(events(RadixOperandEvents.forest ps [])o).
Proof. intro Fit;pose proof(@E.walk_forest unit ps Fit [] (E.c E.EndEvents[])(var tt))as R.
 pose proof(@transfer _ _ _ fromE(fun _:unit=>o)E.pos E.table epolar ev_hit _ _ _ _ R)as H.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename fromE(E.drawn ps)))(node(Visit E.Scan)[node(Eval M.EndEvents)[];o]))(E.fees ps)(E.fees ps)
 (equation(sub_term(fun _:unit=>o)(rename fromE(E.tape(RadixOperandEvents.forest ps [])(E.c E.EndEvents[]))))o))in H.
 unfold E.drawn in H;rewrite rename_twice in H;change(fun x=>fromE(E.Keep x))with base in H;
 rewrite <-pick_base,pick_ground,tape_events in H;exact H. Qed.
Definition dmap s:=Core(Q.from s).
Lemma dhit p n g:D.table p n=Some g->table(dmap p)(dmap n)=Some(place dmap g).
Proof. intro H;pose proof(core_hit _ _ (@Q.hit p n g H))as R;rewrite place_twice in R;exact R. Qed.
Lemma duplicate {A:Set} bs(o:term label A):W.path pos table(equation(bytes bs)(node(Core(Q.Copy D.Clone))[o]))(D.charge bs)(D.charge bs)
 (equation(node(Core(Q.Copy D.Pair))[bytes bs;bytes bs])o).
Proof. pose proof(@D.word unit bs(var tt))as R.
 pose proof(@transfer _ _ _ dmap(fun _:unit=>o)D.pos D.table Q.polar dhit _ _ _ _ R)as H.
 unfold graft,D.cloning,D.outcome,D.pair,D.raw in H;cbn [place sub_graph D.c rename sub_term map]in H;
 rewrite !rename_twice in H;change(fun z=>dmap(D.Keep z))with base in H;rewrite !wordE,!raw_word in H;exact H. Qed.
Lemma words_ground {A B0:Set}(f:A->term label B0)w ts:sub_term f(word_bank w ts)=word_bank w ts.
Proof. induction ts;unfold word_bank in *;cbn [M.output M.c rename sub_term map];rewrite ?IHts;try reflexivity.
 change(sub_term f(rename fromM(M.bytes(digits(S(S w))(token_word a)))))with(sub_term f(bytes(digits(S(S w))(token_word a))));rewrite word_ground;reflexivity. Qed.
Lemma eval_path {A:Set} w es d ts(o:term label A):length d=w->number d<2^w->M.safe w es(number d)->
 W.path pos table(equation(tape es)(node(Eval M.Run)[bytes d;word_bank w ts;o]))(M.cost w es)(M.cost w es)
 (equation(word_bank w(snd(read_rev es(number d)ts)))o).
Proof. intros Len N Safe;pose proof(@M.evaluate unit es w d ts(M.c M.Nil[])(var tt)Len N Safe)as R.
 pose proof(@transfer _ _ _ fromM(fun _:unit=>o)M.pos M.table mpolar val_hit _ _ _ _ R)as H.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(tape es))(node(Eval M.Run)[sub_term(fun _:unit=>o)(bytes d);sub_term(fun _:unit=>o)(word_bank w ts);o]))
 (M.cost w es)(M.cost w es)(equation(sub_term(fun _:unit=>o)(word_bank w(snd(read_rev es(number d)ts))))o))in H;
 rewrite tape_ground,word_ground,!words_ground in H;exact H. Qed.
Print Assumptions duplicate.
Lemma peel {A:Set} ps w m pt(h bank o:term label A):W.path pos table(equation(picked_rows ps)(processor w m pt h bank o))2 2
 (equation(picked_rows ps)(node(Visit E.Scan)[node(Eval M.EndEvents)[];node(New Collect)[bytes(digits w 0);archive m(rename syntax pt)h bank o]])).
Proof. destruct ps as [|[b x]ps]. all:eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma collect {A:Set} es w(o:term label A):W.path pos table(events es(node(New Collect)[bytes(digits w 0);o]))
 (1+(D.charge(digits w 0)+1))(1+(D.charge(digits w 0)+1))
 (equation(tape es)(node(Eval M.Run)[bytes(digits w 0);word_bank w[global_token 0];o])).
Proof. eapply W.step with(u:=equation(bytes(digits w 0))(node(Core(Q.Copy D.Clone))[node(New Start)[tape es;o]])).
 - destruct es as [|[k p|b]es];apply W.firing;reflexivity.
 - eapply W.link;[apply duplicate|]. apply W.one,W.firing;reflexivity.
Qed.
Lemma expand w n:(9*w+17)*n=5*n+(3*w+4)*(3*n). Proof. nia. Qed.
Theorem catalog_words {A:Set} m pt lib(h bank o:term label A) src w:
 T.represents pt(CompactRecords.library_node lib)->T.width_ok src pt->src<=w->CompactRecords.nodes(CompactRecords.library_node lib)<2^w->
 exists d,W.path pos table(entry m pt h bank o w)d d
 (equation(word_bank w(RadixCatalog.catalog_text(RadixOperands.file_operands lib)))(archive m(rename syntax pt)h bank o)) /\
 d<=5*agents pt+(9*w+17)*CompactRecords.nodes(CompactRecords.library_node lib)+3*w+10.
Proof. intros Rep Width Wide Space;destruct(complete Rep)as [x [-> Eq]];set(ps:=choose File x []);set(es:=RadixOperandEvents.forest ps []).
 set(ar:=archive m(rename syntax(drawing x))h bank o);set(z:=digits w 0).
 assert(Small:Bounds.sizes ps<=Bounds.nodes x)by(pose proof(Bounds.selected_nodes x File [])as S0;cbn [Bounds.sizes fold_right]in S0;unfold ps;lia).
 assert(Range:Bounds.nodes x<2^w)by(unfold Bounds.nodes;now rewrite <-Eq).
 assert(Aligned:Forall2 meaning ps(RadixOperands.file_operands lib))by(apply selected_operands;exact(eq_sym Eq)).
 assert(Safe:M.safe w es 0).
 { apply Bounds.forest_guarded;[apply Bounds.selected_width;[eapply Bounds.shape_width;[exact Width|exact Wide]|constructor]|lia|exact I]. }
 assert(Zero:number z=0)by(unfold z;apply digits_number;lia).
 destruct(@share A x m h bank o w)as [d [Clone C0]].
 pose proof(@event_path A ps(node(New Collect)[bytes z;ar])(Bounds.regular_selection Aligned))as Walk.
 pose proof(@eval_path A w es z[global_token 0]ar(digits_length _ _))as Finish;rewrite Zero in Finish.
 specialize(Finish ltac:(lia)Safe);unfold es in Finish;rewrite(tokens_of_forest Aligned)in Finish;cbn [read_rev snd]in Finish;fold es in Finish.
 exists(d+(2+(E.fees ps+((1+(D.charge z+1))+M.cost w es))));split.
 - eapply W.link;[exact Clone|];eapply W.link;[apply peel|];eapply W.link;[exact Walk|];eapply W.link;[apply collect|exact Finish].
 - pose proof(Bounds.batch_cost ps)as WalkBound;pose proof(Bounds.forest_count ps [])as EC;pose proof(M.work w es)as WorkBound.
   assert(EventBound:length es<=3*Bounds.nodes x)by(fold es in EC;cbn [length]in EC;lia).
   pose proof(Nat.mul_le_mono_l _ _ (3*w+4) EventBound)as Expanded.
   unfold D.charge,z;rewrite digits_length,Eq;fold(Bounds.nodes x);clear -C0 WalkBound Small WorkBound Expanded.
   rewrite expand;unfold Bounds.nodes in *;lia.
Qed.
Print Assumptions catalog_words.

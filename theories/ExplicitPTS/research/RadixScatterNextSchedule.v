From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextMaster.
From PTSrk.ExplicitPTS.research Require RadixScatterNextMasterJob RadixScatterNextParallel RadixScatterNextLinearTrace RadixPorts RadixDriveRules RadixLevelHost RadixLevelDriver RadixStoredLevel RadixLevelGather RadixCatalogCost RadixCatalog RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixScatterNextMasterJob. Module P:=RadixScatterNextParallel. Module U:=RadixScatterNextLinearTrace.
Local Abbreviation run:=(P.trail positive table).
Lemma timed_tick {X:Set} h ww(o:term symbol X):run(equation(gauge h)(node(Clock H.Tick)[word ww;o]))(H.ticks h(length ww))(H.ticks h(length ww))(equation(node(Clock H.Done)[gauge h;word ww])o).
Proof. apply P.unary;pose proof(@U.install _ _ _ _ clock H.positive positive H.table table clock_pol clock_hit (fun _:unit=>o) _ _ _ (@H.tick unit h ww(var tt)))as F.
 unfold graft,H.gauge,H.word,H.c in F;cbn [place sub_graph rename sub_term map]in F;rewrite !rename_twice,!J.sub_word in F;exact F. Qed.
Lemma clock_size {X:Set} bs e(o:term symbol X):length bs=6+2*e->run(equation(word bs)(node(Clock(H.Floor H.T.Six false))[gauge 15;o]))(S(length bs))(S(length bs))(equation(node(Clock H.Sized)[gauge(15+e)])o).
Proof. intro Fit;apply P.unary;pose proof(@U.install _ _ _ _ clock H.positive positive H.table table clock_pol clock_hit(fun _:unit=>o) _ _ _(@H.gauge_size unit bs e(var tt)Fit))as F.
 unfold graft,H.gauge,H.word,H.c in F;cbn [place sub_graph rename sub_term map]in F;rewrite !rename_twice,!J.sub_word in F;exact F. Qed.
Section Plan.
Variables (b q:nat)(ts:list ClosedTarget.tree)(ww:list bool).
Local Abbreviation f:=(RadixScatterNextInputs.field_for_words q).
Local Abbreviation rw:=(RadixCatalogCost.field_bits b q).
Local Abbreviation aw:=(RadixLevelGather.aw f).
Local Abbreviation n:=(length(RadixCatalog.catalog_bank ts)).
Local Abbreviation vs:=(RadixCatalog.padded_atlas ts).
Local Abbreviation depth:=(15+NetBits.exponent q).
Definition value {X:Set} j:term symbol X:=J.cell aw rw(RadixStoredLevel.batch ts j f).
Definition jobrow {X:Set} j:term symbol X:=J.row f n vs ww j.
Definition pkg {X:Set}:term symbol X:=J.source f n vs ww.
Fixpoint jobs {X:Set}(js:list nat):term symbol X:=match js with []=>z|j::tl=>cons_(jobrow j)(jobs tl)end.
Fixpoint received {X:Set}(js:list nat)(acc:term symbol X):=match js with []=>acc|j::tl=>received tl(cons_(value j)acc)end.
Definition spawn {X:Set}js(acc o:term symbol X):=equation(jobs js)(c Spawn[gauge depth;pkg;acc;o]).
Definition returned {X:Set}js(acc o:term symbol X):=equation(node(Clock H.Done)[gauge depth;word ww])(c EndClock[J.raw f vs;word(digits f n);received js acc;o]).
Definition delay:=H.ticks depth(length ww).
Definition cost j:=4+I.level_charge ts q j(length ww).
Definition costs js:=fold_right Nat.add 0(map cost js).
Lemma sub_jobs {X Y:Set}(k:X->term symbol Y)js:sub_term k(@jobs X js)=jobs js.
Proof. induction js;[reflexivity|cbn [jobs cons_ sub_term map];unfold jobrow at 1;rewrite J.sub_row,IHjs;reflexivity]. Qed.
Lemma sub_received {X Y:Set}(k:X->term symbol Y) js:forall acc,sub_term k(@received X js acc)=received js(sub_term k acc).
Proof. induction js;intros;[reflexivity|cbn [received];rewrite IHjs;unfold cons_,value;cbn [sub_term map];rewrite J.sub_cell;reflexivity]. Qed.
Lemma received_names {X:Set}js:forall acc,names(@received X js acc)=names acc.
Proof. induction js;intro;[reflexivity|cbn [received];rewrite IHjs;unfold cons_,value;cbn [names flat_map];rewrite J.names_cell,app_nil_r;reflexivity]. Qed.
Lemma after_job {X:Set}js j(acc o:term symbol X):equivalent
 (fresh(beside(equation(value j)(var None))(returned js(cons_(var None)(raise acc))(raise o))))
 (returned js(cons_(value j)acc)o).
Proof. replace(@value(option X)j)with(raise(@value X j))at 1 by(apply J.sub_cell).
 eapply across;[apply under_wire,components;[apply swap|constructor]|].
 eapply across;[apply forward|].
 - unfold returned,c,gauge,word;cbn [free_names names flat_map];rewrite !J.names_word,J.names_raw,received_names;unfold cons_;cbn [names flat_map];rewrite !app_nil_r,!wires_raised;cbn [List.app];change(occurrences([None]++map Some(names acc)++map Some(names o))=1);rewrite !none_app,!none_raised;reflexivity.
 - unfold returned,c,gauge,word,J.raw;cbn [sub_graph sub_term map];rewrite !J.sub_word,J.sub_atlas,sub_received;unfold cons_;cbn [sub_term map];rewrite !lowered;constructor. Qed.
Lemma spawn_step {X:Set} j js(acc o:term symbol X):run(spawn(j::js)acc o)1 1
 (fresh(beside(equation(jobrow j)(c Leaf1[var None]))(spawn js(cons_(var None)(raise acc))(raise o)))).
Proof. unfold spawn;cbn [jobs];apply P.one_closed.
 lazymatch goal with |- _ = ?rhs => change(Some(fresh(beside(equation(raise(jobrow j))(c Leaf1[var None]))(equation(raise(jobs js))(c Spawn[raise(gauge depth);raise pkg;cons_(var None)(raise acc);raise o]))))=rhs)end.
 unfold raise at 1 2 3 4;unfold jobrow,pkg,gauge,word;rewrite J.sub_row,sub_jobs,J.sub_word,J.sub_source;reflexivity. Qed.
Theorem staggered:(0<b)->(RadixCatalog.operands_size ts<=q)->(length ww=NetBits.width b q)->
 forall js,Forall(fun j=>j<RadixCatalog.exponent ts)js->forall(X:Set)(acc o:term symbol X),
 exists w,run(spawn js acc o)(length js+3+delay)w(returned js acc o) /\ w<=costs js+3+delay.
Proof. intros B0 Fit WW js Valid;induction Valid as[|j js LJ Valid IH];intros X acc o.
 - exists(1+(1+(1+delay)));split;[|unfold costs;cbn;lia].
   replace(length([]:list nat)+3+delay)with (1+(1+(1+delay)))by reflexivity.
   eapply P.append with(d:=1)(w:=1);[apply P.one_closed;reflexivity|].
   eapply P.append with(d:=1)(w:=1);[apply P.one_closed;reflexivity|].
   eapply P.append with(d:=1)(w:=1);[apply P.one_closed;reflexivity|].
   apply timed_tick.
 - destruct(IH(option X)(cons_(var None)(raise acc))(raise o))as[wr[Right RC]].
   destruct(@J.run_job X b q ts j ww B0 Fit LJ WW)as[dl[wl[Left[DL WC]]]].
   assert(Cover:run(fresh(beside(equation(jobrow j)(c Leaf1[var None]))(spawn js(cons_(var None)(raise acc))(raise o))))(length js+3+delay)(wl+wr)
   (fresh(beside(equation(value j)(var None))(returned js(cons_(var None)(raise acc))(raise o))))).
   { eapply(@P.cover _ positive table arity 24 signature _ _ _ _ _ Right _ dl wl);[exact Left|apply J.start_legal|apply J.start_names|unfold H.duration in DL;fold delay in DL;lia]. }
   exists(1+(wl+wr));split;[|cbn [costs map fold_right];change(1+(wl+wr)<=cost j+costs js+3+delay);unfold cost;lia].
   change(run(spawn(j::js)acc o)(1+(length js+3+delay))(1+(wl+wr))(returned js(cons_(value j)acc)o)).
   eapply P.append;[apply spawn_step|eapply P.after;[exact Cover|lia|apply after_job]]. Qed.
End Plan.
Print Assumptions staggered.

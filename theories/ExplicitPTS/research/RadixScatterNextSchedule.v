From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextMaster.
From PTSrk.ExplicitPTS.research Require RadixScatterNextMasterJob RadixScatterNextParallel RadixLevelGather RadixStoredLevel RadixCatalogCost RadixCatalog RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixScatterNextMasterJob. Module P:=RadixScatterNextParallel.
Local Abbreviation run:=(P.trail positive table).

(** Spawn passes the result wire to the tail of the list. When the
    collector reaches this slot, Split and More must wait for one another.
    The first to arrive stays on the wire without doing any work. *)
Section Plan.
Variables (b q:nat)(ts:list ClosedTarget.tree)(ww:list bool).
Local Abbreviation f:=(RadixScatterNextInputs.field_for_words q).
Local Abbreviation rw:=(RadixCatalogCost.field_bits b q).
Local Abbreviation aw:=(RadixLevelGather.aw f).
Local Abbreviation n:=(length(RadixCatalog.catalog_bank ts)).
Local Abbreviation vs:=(RadixCatalog.padded_atlas ts).
Definition value {X:Set} j:term symbol X:=J.cell aw rw(RadixStoredLevel.batch ts j f).
Definition jobrow {X:Set} j:term symbol X:=J.row f n vs ww j.
Definition pkg {X:Set}:term symbol X:=J.source f n vs ww.
Fixpoint jobs {X:Set}(js:list nat):term symbol X:=match js with []=>z|j::tl=>cons_(jobrow j)(jobs tl)end.
Definition spawn {X:Set}js(acc o:term symbol X):=equation(jobs js)(c Spawn[pkg;acc;o]).
Fixpoint pending {X:Set}(js:list nat)(o:term symbol X):term symbol X:=
 match js with
 | [] => c Close[pkg;o]
 | j::tl => let a:=RadixStoredLevel.batch ts j f in
            c Wrap[J.asks a;J.fields aw rw a;pending tl o]
 end.
Definition returned {X:Set}js(acc o:term symbol X):=equation acc(c Collect[pending js o]).
Definition cost j:=7+I.level_charge ts q j(length ww).
Definition costs js:=fold_right Nat.add 0(map cost js).
Lemma sub_jobs {X Y:Set}(k:X->term symbol Y)js:sub_term k(@jobs X js)=jobs js.
Proof. induction js;[reflexivity|cbn [jobs cons_ sub_term map];unfold jobrow at 1;rewrite J.sub_row,IHjs;reflexivity]. Qed.
Lemma raise_pending {X:Set}js(o:term symbol X):pending js(raise o)=raise(pending js o).
Proof.
 unfold raise;induction js;cbn [pending c sub_term map].
 - unfold pkg;rewrite J.sub_source;reflexivity.
 - rewrite J.sub_asks,J.sub_fields,IHjs;reflexivity.
Qed.
Lemma spawn_step {X:Set} j js(acc o:term symbol X):run(spawn(j::js)acc o)1 1
 (fresh(beside(equation(jobrow j)(c Leaf1[var None]))(spawn js(cons_(var None)(raise acc))(raise o)))).
Proof. unfold spawn;cbn [jobs];apply P.one_closed.
 lazymatch goal with |- _ = ?rhs => change(Some(fresh(beside(equation(raise(jobrow j))(c Leaf1[var None]))(equation(raise(jobs js))(c Spawn[raise pkg;cons_(var None)(raise acc);raise o]))))=rhs)end.
 unfold raise at 1 2 3;unfold jobrow,pkg;rewrite J.sub_row,sub_jobs,J.sub_source;reflexivity. Qed.

Definition ready {X:Set}(acc out:term symbol X):graph symbol(option X):=
 equation(var None)(c Split[raise acc;raise out]).
Lemma splice {X:Set} j(acc out:term symbol X):
 equivalent (fresh(beside(equation(value j)(var None))(ready acc out)))
            (equation(value j)(c Split[acc;out])).
Proof.
 replace(@value(option X)j)with(raise(@value X j))at 1 by(apply J.sub_cell).
 eapply across;[apply under_wire,components;[apply swap|constructor]|].
 eapply across;[apply forward|].
 - unfold ready,c;cbn [free_names names flat_map];rewrite !wires_raised.
   change(occurrences([None]++(map Some(names acc)++(map Some(names out)++[])))=1).
   rewrite !none_app,!none_raised;reflexivity.
 - unfold ready,c;cbn [sub_graph sub_term map];rewrite !lowered;constructor.
Qed.

Theorem staggered:(0<b)->(RadixCatalog.operands_size ts<=q)->(length ww=NetBits.width b q)->
 forall js,Forall(fun j=>j<RadixCatalog.exponent ts)js->forall(X:Set)(acc o:term symbol X),
 exists d w,run(spawn js acc o)d w(returned js acc o) /\
 d<=4*length js+1+J.span q(length ww) /\ w<=costs js+1.
Proof.
 intros B0 Fit WW js Valid;induction Valid as[|j js LJ Valid IH];intros X acc o.
 - exists 1,1;split;[apply P.one_closed;reflexivity|unfold costs;cbn [map fold_right length];lia].
 - destruct(IH(option X)(cons_(var None)(raise acc))(raise o))as[dr[wr[Right[DR WR]]]].
   destruct(@J.run_job X b q ts j ww B0 Fit LJ WW)as[dl[wl[Left[DL WL]]]].
   assert(R:run(spawn js(cons_(var None)(raise acc))(raise o))(dr+1)(wr+1)
             (ready acc(pending js o))).
   { eapply P.append;[exact Right|]. unfold returned,ready;rewrite raise_pending.
     apply P.one_closed;reflexivity. }
   pose proof (@P.join_waiting _ positive table X _ _ _ _ _ _ _ _ Left R
     ltac:(repeat split;apply skip;reflexivity)
     ltac:(repeat split;apply skip;reflexivity))as Both.
   exists (1+(Nat.max dl(dr+1)+2)),(1+(wl+(wr+1)+2));split.
   + eapply P.append;[apply spawn_step|].
     eapply P.append;[eapply P.after;[exact Both|lia|apply splice]|].
     change 2 with (1+1);eapply P.append;
       [apply P.one_closed;reflexivity|apply P.one_closed;reflexivity].
   + change (4*length(j::js)+1+J.span q(length ww)) with (4*S(length js)+1+J.span q(length ww)).
     change (costs(j::js)) with (cost j+costs js);unfold cost;lia.
Qed.
End Plan.
Print Assumptions staggered.

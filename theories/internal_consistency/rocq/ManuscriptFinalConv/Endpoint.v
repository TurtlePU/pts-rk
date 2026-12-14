(** Conversion in the strengthened whole-source typing fold. Slot zero supplies
    the existing certificate. Slot one determines the grade of both selections
    and supplies the signed replay at those classifier wires. *)
From Stdlib Require Import List.
From ManuscriptFinalConv Require Source Grade Replay Evidence Cost Ports.
From ManuscriptFinalWalk Require Main.
From ManuscriptFinalChildStrong Require Read Ports.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation k:=SubjectTags.conversion_case.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation pick G e d C X A i:=(FormationChoice.selected G(t e)(e 1)d C X A i).
Local Abbreviation pair v q A:=(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(v 6)(v 7)(v 8)q(v 4)(v 5)A(v 10)).
Definition frame G e v a b z:=Replay.data G(t e)(Source.key b)(ManuscriptFinalConv.Ports.carrier b)z(v 0)(v 1)(v 6)(a 5)(v 3)(a 7)
  (v 15)(v 16)(v 17)(v 18).
Definition selected G e v a b z A i:= (frame G e v a b z *
 (pick G e(v 0)(v 1)(a 5)A i * pick G e(v 0)(v 1)(v 3)(v 9)(v 10)))%type.
Lemma inputs G e c v a b z u q(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (good:Main.guard G e v)(physical:ManuscriptFinalConv.Ports.facts G(t e)v a b)(digit:derives G(Request.stage(t e)(ManuscriptFinalConv.Ports.carrier b)z))
 (room:le G(it 512 z)(v 22))(chosen:derives G(Read.chosen e(v 0)(v 1)(a 5)(ManuscriptFinalConv.Ports.carrier b)u))
 (child:derives G(Read.pair v(v 6)(v 7)(v 8)(b 9)(b 10)u q)):
 (selected G e v a b z(u 2)(u 4) * derives G(pair v q(u 2)))%type.
Proof.
 destruct physical as [signed depth rank ls rs eqcap slotcap lhs rhs subject marks].
 pose(old:=FormationChoice.Select G(t e)(e 1)(v 0)(v 1)(a 5)(u 2)(u 4)(u 1)(u 0)(u 3)(u 5)
    (and_left _ _ _ chosen)(and_left _ _ _(and_right _ _ _ chosen))
    (transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ chosen))slotcap)).
 pose(new:=Request.formation _ _ _ _ (and_left _ _ _(and_right _ _ _ asked))).
 pose(i:=Grade.at_side _ _ _ _ _ _ _ _ _ _ _ _ world depth rank eqcap lhs old).
 pose(j:=Grade.at_side _ _ _ _ _ _ _ _ _ _ _ _ world depth rank eqcap rhs new).
 pose(banks:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ asked)))).
 pose(funds:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ asked)))).
 pose(sizes:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ funds)))))).
 pose(smaller:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _)room).
 split.
 - split;[|exact(old,new)]. constructor;try assumption;[exact(and_left _ _ _ banks)|
    exact(and_left _ _ _(and_right _ _ _ banks))|exact(transitive _ _ _ _ smaller(Main.raw_room _ _ _ good))|
    exact(transitive _ _ _ _ smaller(and_left _ _ _ sizes))].
 - apply and_intro.
   + eapply(ArithmeticFactTransport.transport _ _ _ Rule[v 6;v 7;v 8;q;b 9;u 2;u 4] _).
     * repeat split;first[exact subject|exact(transitivity _ _ _ _ (symmetry _ _ _ i)j)|apply eq_reflexivity|exact tt].
     * exact(and_left _ _ _ child).
   + exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)marks(and_right _ _ _ child)).
Qed.
Definition action G e c v a b:=forall J f,mv G J f->forall z A i q,
 let e':=act f e in let v':=act f v in
 Schema.world J e'->derives J(Request.inputs(t e')(e' 1)(rn f c)v')->Main.guard J e' v'->
 selected J e' v'(act f a)(act f b)z A i->
 le J(it 512 z)(v' 22)->le J q z->derives J(pair v' q A)->derives J(Request.result v').
Theorem at_site G e c v a b (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v k a b)(guard:Main.guard G e v)(calls:Main.children G e k a b)
 (use:action G e c v a b):derives G(Request.result v).
Proof.
 pose(header:=ManuscriptFinalConv.Ports.physical _ _ _ _ _ _ world asked site).
 eapply(ManuscriptFinalChildStrong.Ports.conversion_subject G e c v a b _ world asked site guard calls).
 intros J f m z u q digit room choice price typed;rewrite Schema.result_ren.
 pose(tr:=Schema.move _ _ _ _ m world). pose(safe:=Main.move _ _ _ _ _ m guard).
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req.
 pose(rows:=inputs J(act f e)(rn f c)(act f v)(act f a)(act f b)z u q tr req safe
   (ManuscriptFinalConv.Ports.move _ _ _ _ _ _ _ m header)digit room choice typed).
 exact(use J f m z(u 2)(u 4)q tr req safe(fst rows)room price(snd rows)).
Qed.
Theorem with_replay (run:Replay.service):Main.writer k.
Proof.
 intros G e c v a b world asked site guard calls;apply(at_site _ _ _ _ _ _ world asked site guard calls).
 unfold action;cbv zeta. intros J f m z A i q tr req safe [data [old new]] room amount typed.
 pose(path:=run J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr data old new).
 pose(fm:=FormationChoice.formed _ _ _ _ _ _ _ _ old).
 pose(size:=Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ fm)))).
 pose(fee:=Cost.funded J(act f e)(rn f c)(act f v)A q z tr req safe
 (Cost.low _ _ _ _ tr(Replay.typing_cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data)
   (Replay.digit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data))size amount).
 exact(Cost.finish _ _ _ _ _ _ _ req fee room typed path).
Qed.
Print Assumptions with_replay.

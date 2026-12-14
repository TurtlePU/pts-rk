(** One set of witnesses shared by the small checker, its depth model and
    tagger, and the prescribed original trace. No certificate-size bound on p
    is substituted for its inference-height bound. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticArgumentPruning ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormationGraph Require MeasuredRow ProductRows.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptLookupFull Require Rows.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Definition params(t:env)tags q R H K d D X c i:=nth i[q;R;H;K;t 0;t 1;t 18;t 19;tags;d;D;X;c]Zero.
Definition local(e v:env):=Rows.rows(e 0)(e 1)(Schedule.depth(e 0))(e 2)(tj(e 9)(e 10)(e 11)(U(v 0)))(e 12)
 (v 1)(v 5)(e 3)(v 2)(v 3).
Definition formed(e v:env):=Faithful.formed(e 4)(e 5)(e 8)(e 9)(e 10)(e 11)(v 0)(v 1)(v 2)(v 3)(v 4).
Definition data(e v:env):=And(local e v)(And(formed e v)(Depth.tree(e 6)(e 7)(v 1)(v 5))).
Definition bound(e:env):=Measured.charge(e 4)(e 12).
Definition template:=data(fun i=>Var(6+i))Var.
Definition packet(e:env):=RoundLogic.locals 6(bound e)template(RoundLogic.front 13 e)(fun _=>Zero).
Lemma literal e a:RoundLogic.call template(RoundLogic.front 6 a++RoundLogic.front 13 e)(fun _=>Zero)=data e a.
Proof.
 unfold template,data,local,formed,Rows.rows,Faithful.formed,MeasuredRow.body,Depth.tree,Depth.row,RoundLogic.call;
 cbn [subst_formula];rewrite !fact_subst,Rows.tags_sub,!TagPackets.formula_sub;cbn [map subst_term];
 unfold Schedule.depth,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma moved e f:rename_formula f(packet e)=packet(act f e).
Proof. unfold packet,bound,Measured.charge;rewrite RoundLogic.locals_ren;cbn[rename_term];rewrite TagPackets.ceiling_ren;reflexivity. Qed.
Theorem put G e u p h x m g (v:=Measured.fields u p x m g h)(written:derives G(local e v))
 (known:derives G(formed e v))(height:derives G(Depth.tree(e 6)(e 7)p h)):derives G(packet e).
Proof.
 pose(orig:=and_left _ _ _ known);pose(num:=and_left _ _ _(and_right _ _ _ known)).
 pose(tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ known))).
 pose(width:=ArithmeticAdditionCancellation.extend_right G(e 4)(Storage.ceiling(e 4))).
 pose(tags:=ArithmeticDigitBounds.extend_left G(e 4)(Storage.ceiling(e 4))).
 pose(both:=ArithmeticAdditionCancellation.extend_right G(Add(e 4)(Storage.ceiling(e 4)))(e 12)).
 pose(paid:=and_right _ _ _(and_right _ _ _(and_left _ _ _ written))).
 eapply(RoundLogic.introduce G 6 _ template _ _ v).
 - intros [|[|[|[|[|[|i]]]]]] lt;try lia;unfold v,Measured.fields;cbn[nth].
   all:first[exact(transitive _ _ _ _ paid(ArithmeticDigitBounds.extend_left G _ _))|
    eapply transitive;[|exact(transitive _ _ _ _ width both)];first[exact(Workspace.field _ _ _ _ _ 0 num)|
      exact(Workspace.field _ _ _ _ _ 1 num)|exact(Workspace.field _ _ _ _ _ 0 orig)]|
    eapply transitive;[|exact(transitive _ _ _ _ tags both)];first[exact(Workspace.field _ _ _ _ _ 1 tag)|exact(Workspace.field _ _ _ _ _ 2 tag)]].
 - rewrite literal;exact(and_intro _ _ _ written(and_intro _ _ _ known height)).
Qed.
Theorem read G e Z (has:derives G(packet e))
 (use:forall J f,mv G J f->forall v,derives J(data(act f e)v)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 6 _ template _ _ _ has);intros J f m v b r.
 change(derives J(RoundLogic.call template(RoundLogic.front 6 v++RoundLogic.front 13(act f e))(fun _=>Zero)))in r;
 rewrite literal in r;exact(use _ _ m _ r). Qed.
Theorem selection G t tags q R H K d D X c v (rows:derives G(data(params t tags q R H K d D X c)v))
 (cap:derives G(Le c(t 8))):FormationChoice.selected G t tags d D X(v 2)(v 4).
Proof.
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ (v 1)(v 0)(v 3)(v 5)(and_left _ _ _(and_right _ _ _ rows))
 (and_right _ _ _(and_right _ _ _ rows))(transitive _ _ _ _ (and_right _ _ _(and_right _ _ _(and_left _ _ _(and_left _ _ _ rows))))cap)).
Qed.
Print Assumptions selection.

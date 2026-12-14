(** The local account pays every nonproof conversion field before the child
    digit. Both new proof keys are then charged to that digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalConv Require Write Evidence.
From ManuscriptFinalChild Require Stage Receiver.
From ManuscriptFinalWalk Require Main Telescope.
From ManuscriptWholePair Require Schema Request.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptFormationOffer Require Measured.
From ManuscriptHeightEquality Require Formation Resources.
From ManuscriptArithmeticDecoration Require TagPackets RuleStorage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma low G e p z (world:Schema.world G e)(cap:le G p(t e 8))(st:derives G(Request.stage(t e)p z)):
 le G(it 512(t e 0))z.
Proof.
 pose(entry:=Agreement.entry _ _ _ world). pose(frame:=and_left _ _ _ entry).
 eapply ArithmeticSourceWindowBudget.repeated;[exact(Resources.tower _ _ (and_left _ _ _(and_right _ _ _ entry)))|
  apply Stage.from_source;vm_compute;lia|exact(PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ cap))|
  exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))|exact st].
Qed.
Definition named (v:env) A q:=[v 6;v 7;v 8;A;v 9;q;v 4;v 10;v 5].
Lemma funded G e c v A q z (world:Schema.world G e)(ask:derives G(Request.inputs(t e)(e 1)c v))
 (good:Main.guard G e v)(source:le G(it 512(t e 0))z)(amount:le G A(Storage.ceiling(t e 0)))(key:le G q z):
 forall i,le G(nth i(named v A q)Zero)z.
Proof.
 pose(choice:=and_left _ _ _(and_right _ _ _ ask)).
 pose(prefix:=and_left _ _ _(and_right _ _ _(and_right _ _ _ ask))).
 pose(rank:=and_left _ _ _(and_right _ _ _(and_left _ _ _ choice))).
 pose(cl:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ choice)))).
 pose(tag:=and_right _ _ _(and_right _ _ _(and_left _ _ _ ask))).
 pose(entry:=Agreement.entry _ _ _ world).
 pose(fst:=and_left _ _ _ entry).
 pose(inc:=Formation.original_width _ _ _ fst(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(n:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 1(and_left _ _ _ prefix))inc).
 pose(sz:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _)source).
 pose(wires:=transitive _ _ _ _ (Receiver.tags G(t e 0))(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G(t e 0))source)).
 destruct(Telescope.funds _ _ _ _ _ (Main.account _ _ _ good)n)as [D E].
 pose(ctx:=transitive _ _ _ _ (Telescope.ceiling_bound G(t e 0))
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 128 512 ltac:(lia) G(t e 0))source)).
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn[named nth];try solve[destruct i;apply zero].
 all:try first[exact key|exact(transitive _ _ _ _ D ctx)|exact(transitive _ _ _ _ E ctx)|exact(transitive _ _ _ _ n sz)|
  exact(transitive _ _ _ _ amount wires)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 rank)sz)|
  exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 cl)wires)|
  exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tag)wires)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tag)wires)].
 all:match goal with |- ?Z => idtac "unfunded" Z end.
Qed.
Theorem finish G e c v A q z
 (ask:derives G(Request.inputs(t e)(e 1)c v))(names:forall i,le G(nth i(named v A q)Zero)z)
 (price:le G(it 512 z)(v 22))
 (child:derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(v 6)(v 7)(v 8)q(v 4)(v 5)A(v 10)))
 (signed:derives G(Evidence.packet(v 17)(v 18)z(v 6)A(v 9))):derives G(Request.result v).
Proof.
 pose(funds:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ask)))).
 pose(bank:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ask)))).
 pose(sizes:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ funds)))))).
 pose(pay:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G z)price).
 eapply(Evidence.read _ _ _ _ _ _ _ _ signed);intros J f m x y ep rows;rewrite Schema.result_ren.
 pose proof(m _ child)as ch;rewrite SignedGraft.pair_ren in ch.
 pose proof(m _ ask)as query;rewrite Schema.inputs_ren in query.
 pose proof(m _ pay)as px;cbn[rename_formula]in px;rewrite ArithmeticTermTowerBounds.iterate_rename in px.
 eapply(Write.result J(act f v)(rn f A)(rn f q)ep x y(rn f z)).
 - exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ query)))).
 - intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];cbn[Write.fields nth];try solve[destruct i;apply zero].
   all:first[exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ rows)))|
     exact(m _ (names 0))|exact(m _ (names 1))|exact(m _ (names 2))|exact(m _ (names 3))|
     exact(m _ (names 4))|exact(m _ (names 5))|exact(m _ (names 6))|exact(m _ (names 7))|exact(m _ (names 8))].
 - exact px.
 - exact(m _ (and_left _ _ _ sizes)).
 - exact(m _ (and_right _ _ _ sizes)).
 - exact ch.
 - exact(and_left _ _ _ rows).
 - exact(and_left _ _ _(and_right _ _ _ rows)).
 - exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ rows))).
Qed.

Print Assumptions funded.
Print Assumptions finish.

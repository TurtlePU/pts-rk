(** Side witnesses may originate in independent models. At the old digit both
    their key and their measured height survive copying to common tables. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Side Tiles Staged Carriers.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph GraftBudget MeasuredGraft.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticIteratedEnvironmentBounds ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation px:=Workspace.price.

Theorem common G z R H j c (M:derives G(raw z R))(D:derives G(Depth.model z H))
 (old:derives G(Side.saved z j c)):derives G(MeasuredRow.pack z R z H j c).
Proof.
 eapply(Side.open_frame _ _ _ _ _ old);intros J f mf inner fee packet;rewrite MeasuredRow.ren.
 eapply(Side.read _ _ _ _ _ packet);intros L g mg a fit data;rewrite MeasuredRow.ren.
 pose proof(mg _ (mf _ M))as r;rewrite !model_rename in r.
 pose proof(mg _ (mf _ D))as d;rewrite !Depth.model_ren in d.
 pose(small:=mg _ (ArithmeticScopeCarrier.carrier_bound _ _ _ fee)).
 exact(Carriers.pack _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ data)r
  (and_left _ _ _(and_right _ _ _ data))d(transitive _ _ _ _ (fit 0 ltac:(lia))small)
  (transitive _ _ _ _ (fit 2 ltac:(lia))small)(and_right _ _ _(and_right _ _ _ data))).
Qed.

Definition width z:=it 1024 z.
Lemma width_ren z f:rn f(width z)=width(rn f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma bill G z out (pay:le G(it 2442 z)out):le G(Conversion.fee(width z))out.
Proof.
 change(Conversion.fee(width z))with (subst_term(fun _=>width z)(Conversion.fee(Var 0))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;apply reflexive|].
 unfold width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[|exact pay];apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Theorem publish G z out j c (pay:le G(it 2442 z)out)
 (write:forall J f,mv G J f->forall R H,derives J(raw(width(rn f z))R)->
  derives J(Depth.model(px(width(rn f z)))H)->
  derives J(MeasuredRow.pack(width(rn f z))R(px(width(rn f z)))H(rn f j)(rn f c))):
 derives G(Side.saved out j c).
Proof.
 eapply(Tiles.open_tables G(width z)(px(width z))Zero);intros J f mf R H K rb hb tabs.
 rewrite Side.moved. pose proof(mf _ (bill _ _ _ pay))as charged.
 cbn [rename_formula] in charged;unfold Conversion.fee,Conversion.storage in charged;rewrite ArithmeticScopeCarrier.scope_limit_rename in charged.
 unfold ArithmeticFiniteSetActions.capacity in charged;cbn [rename_term]in charged.
 unfold Workspace.price in charged,hb,tabs;rewrite ?ArithmeticTermTowerBounds.iterate_rename,?width_ren in charged,hb,tabs,rb.
 set(Q:=width(rn f z));set(V:=px Q);set(a:=fun i=>nth i[Q;R;V;H]Zero).
 pose(inc:=ArithmeticTermTowerBounds.increasing 256 J Q);pose(limit:=Staged.store_floor J V).
 apply(Side.put _ _ _ _ (ArithmeticFiniteSetActions.capacity(Succ V))a charged).
 - intros [|[|[|[|i]]]] idx;try lia;first[exact(transitive _ _ _ _ inc limit)|exact limit|exact hb|
   exact(transitive _ _ _ _ rb(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ inc))].
 - exact(and_intro _ _ _ (and_left _ _ _ tabs)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ tabs))
   (write J f mf R H(and_left _ _ _ tabs)(and_left _ _ _(and_right _ _ _ tabs))))).
Qed.
Print Assumptions common.
Print Assumptions publish.

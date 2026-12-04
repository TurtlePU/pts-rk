(** Open a predecessor packet in the same receivers as the original declaration.
    Its measured height may be smaller than its reconstructed proof code. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Packet Reserve Carriers.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFundedBoard Require Three.
From ManuscriptLookupPublish Require Cost.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation U:=(unary TSort).

Theorem tables G q Z (use:forall J f,mv G J f->forall R H,
 derives J(raw(rn f q)R)->derives J(Depth.model(Workspace.price(rn f q))H)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Three.open_tables G q(Workspace.price q)Zero);intros J f m R H K tabs.
 unfold Workspace.price in tabs;rewrite ArithmeticTermTowerBounds.iterate_rename in tabs.
 exact(use J f m R H(and_left _ _ _ tabs)(and_left _ _ _(and_right _ _ _ tabs))).
Qed.

Lemma fee G q z (ticket:le G(it 4070 q)z):le G(it Cost.levels (Workspace.price q))z.
Proof.
 unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone|exact ticket].
 pose proof Cost.four_blocks;lia.
Qed.

Theorem packet G q R H d D X c Z (dst:derives G(raw q R))
 (dim:derives G(Depth.model(Workspace.price q)H))(old:derives G(Reserve.typed q d D X c))
 (use:forall J f,mv G J f->forall g p h,
 derives J(fact(rn f R)(Succ(rn f q))Tree[p;tj(rn f d)(rn f D)(rn f X)(U g)])->
 derives J(Depth.tree(Workspace.price(rn f q))(rn f H)p h)->le J h(rn f c)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Reserve.read _ _ _ _ _ _ _ old);intros J f m inner scoped row.
 eapply(ManuscriptFormationOperator.Packet.read _ _ _ _ _ _ _ row);intros K u v a fits data.
 pose(src:=and_left _ _ _ data). pose(measure:=and_left _ _ _(and_right _ _ _ data)).
 pose proof(v _ (m _ dst))as dest;rewrite !model_rename in dest.
 pose proof(v _ (m _ dim))as height;rewrite !Depth.model_ren in height.
 pose proof(v _ (ArithmeticScopeCarrier.carrier_bound _ _ _ scoped))as width.
 pose(wq:=transitive _ _ _ _ (fits 0 ltac:(lia))width).
 pose(vq:=transitive _ _ _ _ (fits 2 ltac:(lia))width).
 unfold Workspace.price in height;rewrite !ArithmeticTermTowerBounds.iterate_rename in height.
 pose(vx:=transitive _ _ _ _ vq(ArithmeticTermTowerBounds.increasing 256 _ _)).
 pose(rows:=Carriers.pack _ _ _ _ _ _ _ _ _ _ _ src dest measure height wq vx
  (and_right _ _ _(and_right _ _ _ data))).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ rows);intros L k p h t tree measured bound.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in tree.
 unfold Workspace.price in measured;rewrite ArithmeticTermTowerBounds.iterate_rename in measured.
 repeat rewrite ArithmeticEquality.rename_term_comp in tree; repeat rewrite ArithmeticEquality.rename_term_comp in measured; repeat rewrite ArithmeticEquality.rename_term_comp in bound.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply(use L _ ltac:(intros F proof;pose proof(t _ (v _ (m _ proof)))as moved;
   rewrite !ArithmeticDomainSyntax.rename_formula_comp in moved;exact moved)(rn k(a 4))p h tree measured bound).
Qed.
Print Assumptions packet.

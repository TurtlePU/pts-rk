(** Pay the raw, depth and offset tables once. The result keeps its measured
    cut price when it is published on the caller's digit. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRoot Require Intake Start Root.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationOperator Require Side Tiles Staged.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticIteratedEnvironmentBounds ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Start.raw_width.
Local Abbreviation V':=Start.depth_width.
Theorem at_fee G W cap j h out (storage:le G(Planning.allowance W cap)out)
 (write:forall J f,mv G J f->forall S H K,
   derives J(Three.models(Q(rn f W)(rn f cap))(V'(rn f W)(rn f cap))(Board.U(rn f W))S H K)->
   derives J(MeasuredRow.pack(Q(rn f W)(rn f cap))S(V'(rn f W)(rn f cap))H(rn f j)(rn f h))):
 derives G(Side.saved out j h).
Proof.
 eapply(Tiles.open_tables G(Q W cap)(V' W cap)(Board.U W));intros J f m S H K raw_size depth_size tables.
 unfold Board.U in tables;rewrite Root.q_ren,Root.v_ren,Allocate.images_ren in tables.
 rewrite Root.q_ren in raw_size;rewrite Root.v_ren in depth_size.
 pose(answer:=write J f m S H K tables).
 pose(z:=rn f W). pose(c:=rn f cap). pose(b:=Planning.inflate z c).
 pose(qv:=ArithmeticTermTowerBounds.increasing 256 J(Q z c)).
 pose(floor:=Staged.store_floor J(V' z c)).
 pose(bank:=fun i=>nth i[Q z c;S;V' z c;H]Zero).
 rewrite Side.moved. apply(Side.put J _ _ _ (StagePrice.cost z b)bank).
 - pose proof(m _ storage)as cost;cbn [rename_formula]in cost;unfold Planning.allowance in cost;
   rewrite ArithmeticScopeCarrier.scope_limit_rename in cost;unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity in cost;
   cbn[rename_term]in cost;rewrite Board.v_ren in cost;exact cost.
 - intros [|[|[|[|i]]]] valid;try lia;unfold bank;cbn[nth].
   + exact(transitive _ _ _ _ qv floor).
   + exact(transitive _ _ _ _ raw_size(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv)).
   + exact floor.
   + exact depth_size.
 - exact(and_intro _ _ _ (and_left _ _ _ tables)(and_intro _ _ _(and_left _ _ _(and_right _ _ _ tables))answer)).
Qed.

Definition publish G W cap j h lo out (wc:le G W lo)(cc:le G cap lo)
 (fee:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out)
 (write:forall J f,mv G J f->forall S H K,
   derives J(Three.models(Q(rn f W)(rn f cap))(V'(rn f W)(rn f cap))(Board.U(rn f W))S H K)->
   derives J(MeasuredRow.pack(Q(rn f W)(rn f cap))S(V'(rn f W)(rn f cap))H(rn f j)(rn f h))):
 derives G(Side.saved out j h).
Proof. exact(at_fee G W cap j h out(transitive _ _ _ _ (Planning.fee G W cap lo wc cc)fee)write). Qed.

Theorem from_occurrence {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 cap lo out (room:le G V(V' W cap))(ucharge:le G hu q)(paid:le G(Intake.price q hu hb)cap)
 (wc:le G W lo)(cc:le G cap lo)(fee:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out):
 derives G(Side.saved out(Intake.result a)(Intake.price q hu hb)).
Proof.
 eapply(publish _ _ _ _ _ _ _ wc cc fee);intros J f m S T K tables.
 pose proof(m _ room)as wide;cbn [rename_formula]in wide;rewrite Root.v_ren in wide.
 rewrite Intake.result_ren.
 exact(Root.at_tables (Intake.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)tables wide(m _ ucharge)(m _ paid)).
Qed.

Lemma depth_room G W V cap (small:le G V W):le G V(V' W cap).
Proof.
 eapply transitive;[exact small|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
 eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(ArithmeticTermTowerBounds.increasing 256)].
Qed.
Theorem from_slots {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 k regs ps i j p lo out (arg_slot:nth_error ps i=Some q)(body_slot:nth_error ps j=Some p)
 (arg_price:le G hu q)(body_price:le G hb p)(depth:le G V W)(wc:le G W lo)
 (cc:le G(RuleGraph.digit k regs ps)lo)(fee:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out):
 derives G(Side.saved out(Intake.result a)(Intake.price q hu hb)).
Proof.
 exact(from_occurrence D(RuleGraph.digit k regs ps)lo out(depth_room _ _ _ _ depth)arg_price
  (Intake.slot _ _ _ _ _ _ _ _ _ _ arg_slot body_slot arg_price body_price)wc cc fee).
Qed.
Print Assumptions from_occurrence.
Print Assumptions from_slots.

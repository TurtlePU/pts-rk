(** Pay the sort-cut receiver and the enlarged planning cap inside one
    physical stage interval. Publish the economic height at the parent key. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRoot Require Root Start Endpoint.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptNestedFamily Require Source Pick Intake.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFormationOperator Require Packet Reserve Tiles Side Staged.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptCutOffset Require Allocate.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticIteratedEnvironmentBounds ArithmeticProjectedRawInput ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation src:=ManuscriptNestedFamily.Intake.width.
Local Abbreviation Q:=Start.raw_width.
Local Abbreviation V:=Start.depth_width.
Lemma storage G lo c (bound:le G c lo):le G(Planning.allowance(src lo)c)(it 2434 lo).
Proof.
 pose(a:=StagePrice.inputs (src lo)c).
 assert(fit:forall i,le G(a i)(src lo))by(intros [|i];[apply reflexive|
  exact(transitive _ _ _ _ bound(ArithmeticTermTowerBounds.increasing 96 G lo))]).
 exact(ArithmeticTermTowerBounds.expression_bound (Planning.allowance(Var 0)(Var 1))G a(src lo)fit).
Qed.
Theorem run G e (D:Source.data G e) R S T K (W:=src(e 0))(c:=e 18)
 (raw:derives G(model W R(Succ W)))
 (models:derives G(Three.models(Q W c)(V W c)(Board.U W)S T K)):
 derives G(MeasuredRow.pack(Q W c)S(V W c)T(Source.result e)c).
Proof.
 pose(inputs:=Intake.rows G e D R raw).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _
   (ArithmeticTermTowerBounds.increasing 96 G(e 0))(Source.raw _ _ D)raw(Source.origin _ _ D)).
 eapply Side.height;[exact(Source.charge _ _ D)|].
 exact(Root.at_seed inputs models(Endpoint.depth_room G W(e 0)c(ArithmeticTermTowerBounds.increasing 96 G(e 0)))
   (Source.arg_price _ _ D)(Source.charge _ _ D)(e 17)(Source.seed_price _ _ D)copy).
Qed.
Theorem install:Pick.use.
Proof.
 intros G e D. set(W:=src(e 0));set(c:=e 18);set(big:=Planning.inflate W c).
 set(inner:=StagePrice.cost W big).
 apply(Reserve.put _ _ _ _ _ _ inner).
 - exact(transitive _ _ _ _ (storage G(e 0)c(Source.cap _ _ D))(transitive _ _ _ _
    (ArithmeticTermTowerBounds.height_monotone 2434 2442 ltac:(lia) G(e 0))(Source.room _ _ D))).
 - eapply(ArithmeticProjectedRawInput.fresh G W);intros J f R m raw.
   rewrite Packet.moved. pose(d:=Source.move _ _ _ _ m D).
   eapply(Tiles.open_tables J(Q(rn f W)(rn f c))(V(rn f W)(rn f c))(Board.U(rn f W))).
   intros I g move S T K sb tb models. rewrite Packet.moved.
   pose(site:=Source.move _ _ _ _ move d).
   unfold Board.U,W,Intake.width in models,sb,tb,raw;rewrite ?Root.q_ren,?Root.v_ren,?Allocate.images_ren,
     !ArithmeticTermTowerBounds.iterate_rename in models,sb,tb.
   pose proof(move _ raw)as srcmodel;rewrite model_rename in srcmodel;unfold W,Intake.width in srcmodel;
     rewrite !ArithmeticTermTowerBounds.iterate_rename in srcmodel.
   pose(rows:=run I (act g(act f e))site(rn g R)S T K srcmodel models).
   set(e':=act g(act f e));set(w:=src(e' 0));set(cap:=e' 18).
   set(q:=Q w cap);set(v:=V w cap).
   pose(qv:=ArithmeticTermTowerBounds.increasing 256 I q).
   pose(floor:=Staged.store_floor I v).
   unfold inner,StagePrice.cost,ArithmeticFiniteSetActions.capacity;cbn [rename_term].
   rewrite !Board.v_ren. unfold big,Planning.inflate,W,Intake.width;cbn [rename_term];
    rewrite !ArithmeticTermTowerBounds.iterate_rename.
   apply(Packet.put _ _ _ _ _ _ (fun i=>nth i[q;S;v;T;e' 11]Zero)).
   + intros [|[|[|[|[|i]]]]] valid;try lia.
     * exact(transitive _ _ _ _ qv floor).
     * exact(transitive _ _ _ _ sb(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ qv)).
     * exact floor.
     * exact tb.
     * exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(Source.grade _ _ site))
         (transitive _ _ _ _ (Endpoint.depth_room I w(e' 0)cap(ArithmeticTermTowerBounds.increasing 96 I(e' 0)))floor)).
   + exact(and_intro _ _ _ (and_left _ _ _ models)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ models))rows)).
Qed.
Print Assumptions storage.
Print Assumptions install.

(** The reconstructed context and converted variable have independent
    source proof keys. Charge their measured heights together with the height
    of the lifted body, even when every proof key exceeds this charge. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRoot Require Start Window Intake.
From ManuscriptMeasuredCut Require Planning Walk.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFundedEntrance Require Root.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutState CutCredit GraftBudget MeasuredRow.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Theorem at_seed {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 cap S T K seed hs (e:=Start.env_for W R cap cu hu a S T K)
 (models:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K))
 (old:le G V(e 0))(paid:le G(CutCredit.cut hs hu hb)cap)
 (tree:derives G(row W R Tree[seed;cj(a 0)(a 1)]))(height:derives G(Depth.tree V H seed hs)):
 derives G(MeasuredRow.pack(e 5)S(e 3)T(Intake.result a)(CutCredit.cut hs hu hb)).
Proof.
 pose(geo:=Start.ambient D models);pose(canon:=Start.canonical D models).
 pose(raw:=and_left _ _ _ models);pose(dim:=and_left _ _ _(and_right _ _ _ models)).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))
  (ArithmeticAdditionCancellation.extend_right G (ArithmeticTermTowerBounds.iterate 1024(Board.b W))
  (Add(Planning.inflate W cap)(GraftBudget.limit(Workspace.price(Board.b W))(Planning.inflate W cap))))).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(vq:=old).
 pose(vv:=transitive _ _ _ _ vq(ArithmeticTermTowerBounds.increasing 256 G(e 5))).
 pose(real:=Start.real D models vv).
 pose(huq:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(Intake.argument_depth D))vq).
 pose(ht:=Carriers.height _ _ _ _ _ _ _ (Intake.dim D)dim vv height).
 pose(bodyht:=Carriers.height _ _ _ _ _ _ _ (Intake.dim D)dim vv(Intake.subject_depth D)).
 pose(rr:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq(Intake.raw D)raw tree).
 pose(seedKey:=Workspace.field _ _ _ _ _ 0 tree).
 pose(store:=and_intro _ _ _ (GraftBudget.raw G _ hs seed(transitive _ _ _ _ seedKey(transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G(Board.b W))))) (and_intro _ _ _ rr ht)).
 pose(v:=CutRequests.fields cb(Intake.body a)hb(Intake.result a)(Root.tape e)seed(CutCodomain.context e)hs).
 destruct(Window.live D models)as [[fr tape]target].
 assert(req:derives G(CutState.ready Planning.request true e v(CutCredit.cut hs hu hb))).
 { apply(CutRequests.assembled _ _ true _ _ _ _ _ _ _ _ _ _).
   - rewrite Planning.frame. unfold CutRequests.match_frame. erewrite RoundLogic.call_ext;[exact fr|apply Start.same].
   - exact(Intake.subject D).
   - exact bodyht.
   - exact store.
   - apply reflexive.
   - exact paid. }
 assert(fit:CutRequests.fit G e v).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia;unfold v,CutRequests.fields;cbn[nth].
   all:first[exact tape|exact target|exact(transitive _ _ _ _ seedKey wq)|
      eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 1 height)|exact(Workspace.field _ _ _ _ _ 1(Intake.subject_depth D))]|exact vq]|
      eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 0(Intake.subject D))|exact(Workspace.field _ _ _ _ _ 1(Intake.subject D))|
      exact(Workspace.field _ _ _ _ _ 1 tree)]|exact wq]]. }
 pose(ans:=Walk.run G true e v(CutCredit.cut hs hu hb)geo canon huq real fit req).
 eapply(CutState.take _ _ _ _ _ ans);intros J f key l m written lim;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ key l(and_left _ _ _(and_right _ _ _ written))(and_right _ _ _(and_right _ _ _ written))lim).
Qed.
Print Assumptions at_seed.

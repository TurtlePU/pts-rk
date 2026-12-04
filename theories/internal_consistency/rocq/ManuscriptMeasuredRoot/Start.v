(** Assemble the first measured request at the two literal cuts. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRoot Require Window Intake.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptMeasuredBetaCut Require Live.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFundedEntrance Require Root.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutState CutBranches GraftBudget.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticAdditionOrder
 ArithmeticTermTowerBounds ArithmeticFormulaSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition raw_width W cap:=Board.Q W(Planning.inflate W cap).
Definition depth_width W cap:=Board.V W(Planning.inflate W cap).
Definition env_for W R cap cu hu a S T K:=Window.measured W R(Planning.inflate W cap)cap cu hu a S T K.
Definition fields (e:env)(a:env) cb hb seed:=CutRequests.fields cb(Intake.body a)hb(Intake.result a)(Root.tape e)
 seed(CutCodomain.context e)seed.

Section Root.
Context {G W R V H a cu hu cb hb q kind payload} (D:Intake.data G W R V H a cu hu cb hb q kind payload)
 {cap S T K} (models:derives G(Three.models(raw_width W cap)(depth_width W cap)(Board.U W)S T K))
 (room:le G V(depth_width W cap))(ucharge:le G hu q)(paid:le G(Intake.price q hu hb)cap).
Let big:=Planning.inflate W cap.
Let e:=env_for W R cap cu hu a S T K.
Let physical:=Window.physical W R big cu a S T K.
Let wid:=ArithmeticTermTowerBounds.increasing 1024 G W.
Let floor:=ArithmeticAdditionCancellation.extend_right G (ArithmeticTermTowerBounds.iterate 1024(Board.b W))
 (Add big(GraftBudget.limit(Workspace.price(Board.b W))big)).
Let wq:=transitive _ _ _ _ wid(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))floor).
Let qb:=Workspace.field _ _ _ _ _ 0(Intake.original D).
Lemma same i:Planning.board e i=physical i.
Proof. do 12(destruct i as [|i];[reflexivity|]);reflexivity. Qed.
Lemma canonical:derives G(CutBranches.setup(Planning.board e)).
Proof. exact(Window.setup D models). Qed.
Lemma ambient:derives G(Inputs.ambient(Planning.board e)).
Proof. rewrite <-(Inputs.applied (Planning.board e)). rewrite (ArithmeticFormulaSubstitution.subst_formula_ext _ _ _ same),Inputs.applied. exact(Window.ambient D models). Qed.
Lemma real:derives G(CutBranches.setup e).
Proof. apply(Window.measured_setup D models room). apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma operand_room:le G(e 11)(e 0).
Proof. exact(transitive _ _ _ _ ucharge(transitive _ _ _ _ qb wq)). Qed.
Lemma source_height:le G hb(e 0).
Proof.
 pose(fee:=transitive _ _ _ _ (CutCodomain.below_charge G hu hb)
  (ArithmeticAdditionOrder.left_monotone _ _ _ _ ucharge)).
 exact(transitive _ _ _ _ (transitive _ _ _ _ fee paid)(CutBranches.cap_width _ _ real)).
Qed.
Lemma fit seed (sq:le G seed q)(ctx:derives G(fact R(Succ W)Tree[seed;CutCodomain.context e])):
 CutRequests.fit G e(fields e a cb hb seed).
Proof.
 destruct(Window.live D models)as [[fr tape]target].
 intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia;unfold fields,CutRequests.fields;cbn[nth].
 all:first[exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0(Intake.subject D))wq)|
 exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1(Intake.subject D))wq)|
 exact source_height|exact target|exact tape|exact(transitive _ _ _ _ sq(transitive _ _ _ _ qb wq))|
 exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 ctx)wq)].
Qed.
Lemma ready seed (sq:le G seed q)(ctx:derives G(fact R(Succ W)Tree[seed;CutCodomain.context e])):
 derives G(CutState.ready Planning.request true e(fields e a cb hb seed)(Intake.price q hu hb)).
Proof.
 pose(dst:=and_left _ _ _ models);pose(dim:=and_left _ _ _(and_right _ _ _ models)).
 pose(vw:=ArithmeticTermTowerBounds.monotone 256 _ _ _ wq).
 pose(ht:=Original.from_tree _ _ _ _ _ _ _ (Intake.raw D)dim vw ctx).
 pose(row:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq(Intake.raw D)dst ctx).
 pose(base:=transitive _ _ _ _ sq(transitive _ _ _ _ qb(transitive _ _ _ _ wid
   (ArithmeticTermTowerBounds.increasing 256 G(Board.b W))))).
 assert(stored:derives G(CutState.stored e(CutCodomain.context e)seed seed))by
  exact(and_intro _ _ _ (GraftBudget.raw _ _ _ _ base)(and_intro _ _ _ row ht)).
 apply(CutRequests.assembled _ _ true _ _ _ _ _ _ _ _ _ _).
 - rewrite Planning.frame. unfold CutRequests.match_frame. erewrite RoundLogic.call_ext;[exact(fst(fst(Window.live D models)))|apply same].
 - exact(Intake.subject D).
 - exact(Carriers.height _ _ _ _ _ _ _ (Intake.dim D)dim room(Intake.subject_depth D)).
 - exact stored.
 - apply ArithmeticAdditionOrder.left_monotone,sq.
 - exact paid.
Qed.
End Root.
Print Assumptions fit.
Print Assumptions ready.

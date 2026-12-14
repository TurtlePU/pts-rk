(** The measured changed-domain cut on the actual stored context seed, with its full-tag action. *)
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
From ManuscriptAnnotatedRetag Require Measured Tight Account.
From ManuscriptShiftInduction Require Selected.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptFullCutObserver Require Schema Seal Tables.
From ManuscriptMeasuredBetaCut Require Live.
From ManuscriptFinalBeta Require Contractum.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedEntrance Require Original.
From ManuscriptShiftNodes Require Space.
From ManuscriptObservationCost Require Payment.
From ManuscriptFormationHeight Require Depth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Definition board W R cap cu hu a S T K oldtag newtag offsets checker (i:nat):=
 match i with
 |21=>oldtag|22=>newtag|23|25=>Space.width W(Start.raw_width W cap)|24=>offsets|26=>checker
 |_=>Start.env_for W R cap cu hu a S T K i end.

Theorem at_seed {G W R V H a cu hu cb hb q kind payload}(D:Intake.data G W R V H a cu hu cb hb q kind payload)
 cap S T K seed hs oldtag newtag offsets checker uf um bf bm
 (e:=board W R cap cu hu a S T K oldtag newtag offsets checker)(E:=Planning.board e)
 (models:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K))
 (old:le G V(e 0))(paid:le G(CutCredit.cut hs hu hb)cap)
 (observers:derives G(Tables.bank e))
 (argtag:derives G(Schema.tag E true cu uf um))(bodytag:derives G(Schema.tag E true cb bf bm))
 (tree:derives G(row W R Tree[seed;cj(a 0)(a 1)]))(height:derives G(Depth.tree V H seed hs)):
 derives G(Answer.result E(Intake.result a)(CutCredit.cut hs hu hb)uf bf).
Proof.
 pose(canon:=Window.setup D models).
 assert(original:derives G(Original.data E(a 2)(a 2)))by exact(Window.data D).
 assert(geo:derives G(Inputs.ambient E)).
 { exact(and_intro _ _ _ (Window.geometry D models)(and_intro _ _ _ (Window.fees (G:=G)(W:=W)(R:=R)(a:=a)(cu:=cu)(big:=Planning.inflate W cap)(S:=S)(T:=T)(K:=K))(Inputs.put _ _ _ _ original))). }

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
 destruct(Live.from_cuts G E cb _ _ _ _ (a 2)(a 2)canon(Window.geometry D models)
 (Window.fees (G:=G)(W:=W)(R:=R)(a:=a)(cu:=cu)(big:=Planning.inflate W cap)(S:=S)(T:=T)(K:=K))original(Intake.subject D)(Intake.term_cut D)(Intake.type_cut D))as [[fr tape]target].
 assert(req:derives G(CutState.ready Planning.request true e v(CutCredit.cut hs hu hb))).
 { apply(CutRequests.assembled _ _ true _ _ _ _ _ _ _ _ _ _).
   - rewrite Planning.frame;exact fr.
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
 assert(env:derives G(Planning.ambient e)).
 { change(derives G(And(And(subst_formula E(Inputs.ambient Var))(subst_formula E(CutBranches.setup Var)))(Le(e 11)(e 0))));rewrite Inputs.applied,CutBranches.setup_sub;exact(and_intro _ _ _(and_intro _ _ _ geo canon)huq). }
 assert(extra:derives G(subst_formula e Tables.X))by(rewrite Tables.applied;exact observers).
 pose(ans:=Measured.run G true e v(CutCredit.cut hs hu hb)extra env real fit req).
 pose(capQ:=transitive _ _ _ _ paid(CutBranches.cap_width _ _ real)).
 apply(Contractum.from_answer G E cb(a 8)(a 9)(a 6)(a 7)(a 2)uf um bf bm(CutCredit.cut hs hu hb)
  wq capQ raw (ManuscriptShiftSchema.Models.fresh _ _ (Tables.weak _ _ observers))(Intake.subject D)bodytag argtag(Intake.numeral D)(Intake.successor D)).
 eapply(Selected.read _ _ _ _ _ _ _ _ ans);intros J f p l m stored lim ln.
 rewrite Selected.moved.
 pose(aligned:=Transport.aligned f e E(fun i=>eq_refl)).
 apply(Selected.put _ _ _ _ _ _ _ p l (Account.stored _ _ _ _ _ _ aligned stored)lim(m _ capQ)).
 rewrite <-(Tight.link true _ _ _ _ _ _ aligned);exact ln.
Qed.
Print Assumptions at_seed.

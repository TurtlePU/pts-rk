(** Construct the physical planning frame from an arbitrary typed subject.
    The unused sort number of the bare anchor is the existing depth numeral;
    the live frame uses the two literal substitutions. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRoot Require Intake.
From ManuscriptMeasuredBetaCut Require Live.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedEntrance Require Original Root.
From ManuscriptFormationGraph Require CutFrames CutAppBase CutSpine CutCollect CutCodomain CutBranches GraftBudget.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticExponentLaws.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation px:=Workspace.price.
Definition physical W R big cu (a:env) S H K:=
 Board.window W R big cu(a 0)(a 1)(a 4)(a 3)(a 5)(a 6)(a 0)S H K.
Definition measured W R big cap cu hu a S H K (i:nat):=match i with
 |8=>cap|11=>hu|_=>physical W R big cu a S H K i end.

Section Board.
Context {G W R V H a cu hu cb hb q kind payload} (D:Intake.data G W R V H a cu hu cb hb q kind payload)
 {big cap S T K} (models:derives G(Three.models(Board.Q W big)(Board.V W big)(Board.U W)S T K))
 (room:le G V(Board.V W big))(inflate:le G cap big).
Let e:=physical W R big cu a S T K.
Let E:=measured W R big cap cu hu a S T K.
Let dst:=and_left _ _ _ models.
Let height:=and_left _ _ _(and_right _ _ _ models).
Let wb:=ArithmeticTermTowerBounds.increasing 1024 G W.
Let floor:=ArithmeticAdditionCancellation.extend_right G (ArithmeticTermTowerBounds.iterate 1024(Board.b W))
 (Add big(GraftBudget.limit(px(Board.b W))big)).
Let base:=transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G(Board.b W))floor.
Let wq:=transitive _ _ _ _ wb(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(Board.b W))base).
Let dw:=ArithmeticTermTowerBounds.monotone 256 G W(Board.Q W big)wq.
Let aux:=ArithmeticDigitBounds.extend_left G(ArithmeticTermTowerBounds.iterate 1024(Board.b W))
 (Add big(GraftBudget.limit(px(Board.b W))big)).
Lemma available:derives G(CutCollect.available e).
Proof.
 apply and_intro;[exact dst|apply and_intro;[exact height|apply and_intro;[exact base|apply and_intro;[apply reflexive|apply and_intro]]]].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact aux].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact aux].
Qed.
Lemma setup:derives G(CutBranches.setup e).
Proof.
 apply and_intro;[exact available|apply and_intro;[exact(Intake.raw D)|apply and_intro;[exact(Intake.argument D)|]]].
 exact(ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ (Intake.raw D)height dw(Intake.argument D)).
Qed.
Lemma geometry:derives G(CutFrames.geometry e).
Proof.
 apply and_intro.
 - pose(arg:=CutCodomain.label_fields _ _ _ _ _ _ _ _(Intake.argument D)).
   pose(body:=CutCodomain.label_fields _ _ _ _ _ _ _ _(Intake.subject D)).
   apply(CutSpine.certify _ _ (CutAppBase.base e));[|exact(fst(fst body))|exact(snd(fst body))].
   intros [|[|[|[|[|i]]]]] valid;try lia.
   all:eapply transitive;[|exact wb];first[exact(fst(fst arg))|exact(snd(fst arg))|exact(fst(fst body))|
     exact(snd(fst body))|exact(Workspace.field _ _ _ _ _ 1(Intake.scope D))].
 - do 3(apply and_intro;[apply eq_reflexivity|]);exact(and_intro _ _ _ wb(and_right _ _ _(and_right _ _ _ models))).
Qed.
Lemma fees:derives G(Fees.conditions e).
Proof. exact(and_intro _ _ _(reflexive _ _)(and_intro _ _ _ floor(eq_reflexivity _ _))). Qed.
Lemma data:derives G(ManuscriptFundedEntrance.Original.data e(a 2)(a 2)).
Proof.
 exact(and_intro _ _ _(Intake.numeral D)(and_intro _ _ _(Intake.context D)
   (and_intro _ _ _(Intake.scope D)(and_intro _ _ _(Intake.successor D)(Intake.numeral D))))).
Qed.
Lemma ambient:derives G(Inputs.ambient e).
Proof. exact(and_intro _ _ _ geometry(and_intro _ _ _ fees(Inputs.put _ _ _ _ data))). Qed.
Lemma live:Live.link G e(a 6)(a 7)(a 8)(a 9).
Proof. exact(Live.from_cuts G e cb _ _ _ _ (a 2)(a 2)setup geometry fees data
  (Intake.subject D)(Intake.term_cut D)(Intake.type_cut D)). Qed.
Lemma measured_setup:derives G(CutBranches.setup E).
Proof.
 apply and_intro;[|exact(and_intro _ _ _(Intake.raw D)(and_intro _ _ _(Intake.argument D)
  (Carriers.height _ _ _ _ _ _ _(Intake.dim D)height room(Intake.argument_depth D))))].
 apply and_intro;[exact dst|apply and_intro;[exact height|apply and_intro;[exact base|apply and_intro;[apply reflexive|apply and_intro]]]].
 - eapply transitive;[exact inflate|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact aux]].
 - eapply transitive;[|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact aux]].
   unfold GraftBudget.limit. apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone,GraftBudget.mono,inflate.
Qed.
End Board.
Print Assumptions setup.
Print Assumptions measured_setup.
Print Assumptions live.

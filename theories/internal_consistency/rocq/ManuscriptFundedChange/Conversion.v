(** Conversion of a typing or equality judgment keeps the original grade.
    The two child ports share the very same image of the old classifier. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericFiniteModel ArithmeticTypedSourceApplicationRules.
From ManuscriptFundedImages Require Image.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedStructural Require Batch Stage Envelope Visible Flat Ports Rank.
From ManuscriptFundedApplication Require Issued.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Rules.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches CutAppChildren RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition clause (signed:bool):=if signed then Flat.convert_eq else Flat.convert.
Local Abbreviation node signed:=(Flat.tag(clause signed)).
Definition grade (signed:bool):=if signed then 8 else 7.
Definition value (signed:bool):=if signed then 9 else 8.
Lemma cutoff G mode e w base n(df:Depth.facts G mode e w base n):derives G(Le(w 5)n).
Proof. destruct mode;[eapply right_equality;[apply ArithmeticEquality.symmetry;exact(Depth.alignment df)|apply successor_right]|];exact(Depth.cutoff df). Qed.
Section Change.
Context {G signed mode e v s a ps n g tape w m}(D:Stage.data G(node signed)mode e v s a ps n g tape w m).
Context (ys:env)(cells:forall i,i<Flat.arity(clause signed)->derives G(Batch.cell mode e w m(Flat.field a i)(ys i))).
Let reg:=Flat.fresh(clause signed)w a ys m.
Let source:=Flat.source G(clause signed)mode e w a(v 3)(Stage.syntax D).
Let origins:=Flat.old G(clause signed)(e 1)(e 2)a(Stage.guard D).
Let at_depth:=two_equal _ _ _ _ _ _ _ _ (fst source)(eq_reflexivity _ _)(fst origins).
Lemma number:derives G(fact(e 2)(Succ(e 1))Natural[a(grade signed);a(value signed)]).
Proof. pose proof(Stage.guard D)as gd;destruct signed;revert gd;cbn[clause grade value];Flat.normalize_guard;intro gd;Flat.take gd. Qed.
Let tm i hi:=and_left _ _ _(and_right _ _ _(cells i hi)).
Let sc i hi:=and_right _ _ _(and_right _ _ _(cells i hi)).
Let rank:=Rank.action _ mode e w tape(v 6)n g(a 2)(a(grade signed))(a(value signed))(Stage.setup D)(Stage.geometry D)
 (Stage.fees D)(Stage.roots D)(Stage.history D)at_depth number.
Lemma fit:Workspace.small G reg(e 7).
Proof.
 pose(mb:=transitive _ _ _ _(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ (Stage.dest D)
    (and_left _ _ _(Stage.num D))(and_right _ _ _(Stage.num D)))(Stage.tip_bound D 2 ltac:(lia))).
 pose(rankCode:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 number)(Stage.wb D)).
 pose(rankValue:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 number)(Stage.wb D)).
 clearbody rank rankCode rankValue.
 destruct signed;intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try destruct i.
 all:first[exact(Stage.tip_bound D 2 ltac:(lia))|exact(Stage.tip_bound D 3 ltac:(lia))|exact mb|
  exact rankCode|exact rankValue|apply zero|exact(and_left _ _ _(cells 0 ltac:(cbn;lia)))|
  exact(and_left _ _ _(cells 1 ltac:(cbn;lia)))|exact(and_left _ _ _(cells 2 ltac:(cbn;lia)))|
  exact(and_left _ _ _(cells 3 ltac:(cbn;lia)))].
Qed.
Lemma guards:derives G(RuleGraph.guard(e 5)(e 6)(node signed)reg).
Proof.
 pose(copied:=Stage.copy D _ _ number).
 clearbody rank copied.
 destruct signed;cbn[clause];Flat.normalize_guard;
 repeat first[exact(Stage.num D)|exact(Stage.context_row D)|apply eq_reflexivity|exact copied|
 exact(sc 0 ltac:(cbn;lia))|exact(sc 1 ltac:(cbn;lia))|exact(sc 2 ltac:(cbn;lia))|exact(sc 3 ltac:(cbn;lia))|apply and_intro].
Qed.
Let eq_image i hi x (row:derives G(CutSpine.act_term mode e(w 5)(w 4)(Flat.field a i)x)):=
 fun kn:derives G(Le(w 5)(a 2))=>Image.agree G mode e(a 2)(w 5)(w 4)(Flat.field a i)(ys i)x(Stage.setup D)(Stage.geometry D)
 kn(snd origins i hi)(tm i hi)row.
Lemma label:derives G(Eq(RuleGraph.label(node signed)reg)(v 3)).
Proof.
 pose(df:=Stage.decoded D _ at_depth).
 pose(kn:=cutoff _ _ _ _ _ _ df).
 clearbody rank.
 destruct signed.
 - pose(vis:=Visible.signed _ _ _ _ (a 0)(a 1)(a 4)(a 5)(a 7)(v 3)(Stage.syntax D)).
   pose(vs:=and_right _ _ _(and_right _ _ _ vis)).
   eapply ArithmeticEquality.transitivity;[|apply ArithmeticEquality.symmetry;exact(and_left _ _ _ vs)].
   apply ArithmeticTypedSourceApplicationRules.ej_equal;try apply eq_reflexivity.
   + exact(eq_image 0 ltac:(cbn;lia) _ (and_left _ _ _(and_right _ _ _ vs)) kn).
   + exact(eq_image 1 ltac:(cbn;lia) _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ vs))) kn).
   + exact(eq_image 3 ltac:(cbn;lia) _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ vs))) kn).
 - pose(vis:=Visible.typed _ _ _ _ (a 0)(a 1)(a 4)(a 6)(v 3)(Stage.syntax D)).
   pose(vs:=and_right _ _ _(and_right _ _ _ vis)).
   eapply ArithmeticEquality.transitivity;[|apply ArithmeticEquality.symmetry;exact(and_left _ _ _ vs)].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;try apply eq_reflexivity.
   + exact(eq_image 0 ltac:(cbn;lia) _ (and_left _ _ _(and_right _ _ _ vs)) kn).
   + exact(eq_image 2 ltac:(cbn;lia) _ (and_right _ _ _(and_right _ _ _ vs)) kn).
Qed.
Lemma ports i j(idx:nth_error(RuleGraph.kids(node signed)reg)i=Some j):
 CutBranches.port G Frame.rel mode e v(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids(node signed)a)i)j.
Proof.
 pose(out:=CutAppChildren.goal_budget G e(node signed)reg fit(Stage.price D)i j idx).
 clearbody out rank.
 assert(valid:i<2)by(destruct signed;do 2(destruct i;[lia|]);destruct i;discriminate).
 pose(fields:=fun z (hz:z<13)=>Stage.fields D z ltac:(lia)).
 pose(tape_fit:=Stage.tape_paid D _ at_depth).
 pose(eqport:=@Ports.equality G mode e v s (CutPlan.at_slot ps i) w tape (a 0)(a 1)m
  (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)(Stage.history D)fields tape_fit(Stage.num D)(Stage.context_row D)
  (fst source)(snd source)).
 destruct signed;destruct i as [|[|i]];try lia;inversion idx;subst j.
 - exact(eqport _ _ _ _ _ _ (fst(Stage.children D 0 ltac:(cbn;lia)))out(tm 0 ltac:(cbn;lia))(tm 1 ltac:(cbn;lia))(tm 2 ltac:(cbn;lia))).
 - exact(eqport _ _ _ _ _ _ (fst(Stage.children D 1 ltac:(cbn;lia)))out(tm 2 ltac:(cbn;lia))(tm 3 ltac:(cbn;lia))rank).
 - apply(Issued.port G mode e v s tape _ _ _ (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)).
   exact(ManuscriptFundedApplication.Ports.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fst source)(snd source)(Stage.less D)(Stage.history D)
     fields tape_fit(Stage.num D)(Stage.context_row D)(fst(Stage.children D 0 ltac:(cbn;lia)))(snd(Stage.children D 0 ltac:(cbn;lia)))out(tm 0 ltac:(cbn;lia))(tm 1 ltac:(cbn;lia))).
 - exact(eqport _ _ _ _ _ _ (fst(Stage.children D 1 ltac:(cbn;lia)))out(tm 1 ltac:(cbn;lia))(tm 2 ltac:(cbn;lia))rank).
Qed.
End Change.
Theorem rule signed:Rules.at_rule(node signed).
Proof.
 apply Envelope.rule,Stage.positive;[destruct signed;cbn;lia|apply Flat.run].
 intros G mode e v s a ps n g tape w m Z h ys D cells pred use.
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ use).
 apply(CutPlan.Replay G Frame.rel mode e v s(node signed)a ps(Flat.fresh(clause signed)w a ys m)h pred
  (label D ys cells)(fit D ys cells)(guards D ys cells)).
 - destruct signed;apply eq_reflexivity.
 - exact(ports D ys cells).
Qed.
Print Assumptions rule.

(** Reflexivity, symmetry and transitivity on the physical signed children. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericFiniteModel ArithmeticTypedSourceApplicationRules.
From ManuscriptFundedImages Require Image.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedStructural Require Batch Stage Envelope Visible Flat Ports.
From ManuscriptFundedApplication Require Issued.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Rules.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches CutAppChildren RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Inductive kind:=reflexive_case|symmetric_case|transitive_case.
Definition node k:=match k with reflexive_case=>Flat.refl|symmetric_case=>Flat.sym|transitive_case=>Flat.trans end.
Local Abbreviation tag k:= (Flat.tag(node k)).
Local Abbreviation image mode e w:= (CutSpine.act_term mode e(w 5)(w 4)).
Lemma cutoff G mode e w base n(df:Depth.facts G mode e w base n):derives G(Le(w 5)n).
Proof. destruct mode;[eapply right_equality;[apply ArithmeticEquality.symmetry;exact(Depth.alignment df)|apply successor_right]|];exact(Depth.cutoff df). Qed.
Section Site.
Context {G k mode e v s a ps n g tape w m}(D:Stage.data G(tag k)mode e v s a ps n g tape w m).
Context (ys:env)(cells:forall i,i<Flat.arity(node k)->derives G(Batch.cell mode e w m(Flat.field a i)(ys i))).
Let reg:=Flat.fresh(node k)w a ys m.
Let source:=Flat.source G(node k)mode e w a(v 3)(Stage.syntax D).
Let origins:=Flat.old G(node k)(e 1)(e 2)a(Stage.guard D).
Let at_depth:=two_equal _ _ _ _ _ _ _ _ (fst source)(eq_reflexivity _ _)(fst origins).
Let eq_image i hi x (row:derives G(image mode e w(Flat.field a i)x)):=
 Image.agree G mode e(a 2)(w 5)(w 4)(Flat.field a i)(ys i)x(Stage.setup D)(Stage.geometry D)
 (cutoff _ _ _ _ _ _ (Stage.decoded D _ at_depth))(snd origins i hi)(and_left _ _ _(and_right _ _ _(cells i hi)))row.
Let tm i hi:=and_left _ _ _(and_right _ _ _(cells i hi)).
Let sc i hi:=and_right _ _ _(and_right _ _ _(cells i hi)).
Lemma fit:Workspace.small G reg(e 7).
Proof.
 pose(mb:=transitive _ _ _ _(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ (Stage.dest D)
    (and_left _ _ _(Stage.num D))(and_right _ _ _(Stage.num D)))(Stage.tip_bound D 2 ltac:(lia))).
 destruct k;intros [|[|[|[|[|[|[|[|i]]]]]]]];try destruct i.
 all: first[exact(Stage.tip_bound D 2 ltac:(lia))|exact(Stage.tip_bound D 3 ltac:(lia))|exact mb|apply zero|
  exact(and_left _ _ _(cells 0 ltac:(cbn;lia)))|exact(and_left _ _ _(cells 1 ltac:(cbn;lia)))|
  exact(and_left _ _ _(cells 2 ltac:(cbn;lia)))|exact(and_left _ _ _(cells 3 ltac:(cbn;lia)))].
Qed.
Lemma guards:derives G(RuleGraph.guard(e 5)(e 6)(tag k)reg).
Proof.
 destruct k;cbn[node];Flat.normalize_guard;
 repeat first[exact(Stage.num D)|exact(Stage.context_row D)|apply eq_reflexivity|
 exact(sc 0 ltac:(cbn;lia))|exact(sc 1 ltac:(cbn;lia))|exact(sc 2 ltac:(cbn;lia))|exact(sc 3 ltac:(cbn;lia))|apply and_intro].
Qed.
Definition left k:=match k with symmetric_case=>1|_=>0 end.
Definition right k:=match k with transitive_case=>2|_=>0 end.
Definition ty k:=match k with reflexive_case=>1|symmetric_case=>2|transitive_case=>3 end.
Lemma label:derives G(Eq(RuleGraph.label(tag k)reg)(v 3)).
Proof.
 assert(syn:derives G(CutFrames.syntax mode e w(ej(a 0)(a 1)(Flat.field a(left k))(Flat.field a(right k))(Flat.field a(ty k)))(v 3)))
 by(destruct k;exact(Stage.syntax D)).
 pose(view:=Visible.signed _ _ _ _ _ _ _ _ _ _ syn).
 pose(values:=and_right _ _ _(and_right _ _ _ view)).
 eapply ArithmeticEquality.transitivity;[|apply ArithmeticEquality.symmetry;exact(and_left _ _ _ values)].
 replace (RuleGraph.label(tag k)reg) with (ej(w 2)(w 3)(ys(left k))(ys(right k))(ys(ty k))) by (destruct k;reflexivity).
 apply ArithmeticTypedSourceApplicationRules.ej_equal;try apply eq_reflexivity.
 - exact(eq_image(left k) ltac:(destruct k;cbn;lia) _ (and_left _ _ _(and_right _ _ _ values))).
 - exact(eq_image(right k) ltac:(destruct k;cbn;lia) _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ values)))).
 - exact(eq_image(ty k) ltac:(destruct k;cbn;lia) _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ values)))).
Qed.
Lemma ports i j(idx:nth_error(RuleGraph.kids(tag k)reg)i=Some j):
 CutBranches.port G Frame.rel mode e v(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids(tag k)a)i)j.
Proof.
 pose(out:=CutAppChildren.goal_budget G e(tag k)reg fit(Stage.price D)i j idx).
 assert(valid:i<length(RuleGraph.kids(tag k)a)).
 { unfold RuleGraph.kids;rewrite length_map.
   assert(b:i<length(RuleGraph.kids(tag k)reg))by(apply nth_error_Some;congruence).
   unfold RuleGraph.kids in b;rewrite length_map in b;exact b. }
 pose(rows:=Stage.children D i valid).
 pose(fields:=fun z (hz:z<13)=>Stage.fields D z ltac:(lia)).
 pose(tape_fit:=Stage.tape_paid D _ at_depth).
 clearbody out;destruct k;destruct i as [|[|i]];try solve[cbn in valid;lia];inversion idx;try subst j.
 - eapply(Issued.port G mode e v s tape _ _ _ (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)).
   eapply(ManuscriptFundedApplication.Ports.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fst source)(snd source)(Stage.less D)(Stage.history D)
     fields tape_fit(Stage.num D)(Stage.context_row D)(fst rows)(snd rows)out (tm 0 ltac:(cbn;lia))(tm 1 ltac:(cbn;lia))).
 - eapply(Ports.equality (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)(Stage.history D)fields tape_fit(Stage.num D)(Stage.context_row D)
    (fst source)(snd source)_ _ _ _ _ _ (fst rows)out(tm 0 ltac:(cbn;lia))(tm 1 ltac:(cbn;lia))(tm 2 ltac:(cbn;lia))).
 - eapply(Ports.equality (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)(Stage.history D)fields tape_fit(Stage.num D)(Stage.context_row D)
    (fst source)(snd source)_ _ _ _ _ _ (fst rows)out(tm 0 ltac:(cbn;lia))(tm 1 ltac:(cbn;lia))(tm 3 ltac:(cbn;lia))).
 - eapply(Ports.equality (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)(Stage.history D)fields tape_fit(Stage.num D)(Stage.context_row D)
    (fst source)(snd source)_ _ _ _ _ _ (fst rows)out(tm 1 ltac:(cbn;lia))(tm 2 ltac:(cbn;lia))(tm 3 ltac:(cbn;lia))).
Qed.
End Site.
Theorem rule k:Rules.at_rule(tag k).
Proof.
 apply Envelope.rule,Stage.positive;[destruct k;cbn;lia|apply Flat.run].
 intros G mode e v s a ps n g tape w m Z h ys D cells pred use.
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ use).
 apply(CutPlan.Replay G Frame.rel mode e v s(tag k)a ps(Flat.fresh(node k)w a ys m)h pred
  (label D ys cells)(fit D ys cells)(guards D ys cells)).
 - destruct k;apply eq_reflexivity.
 - exact(ports D ys cells).
Qed.
Definition refl:=rule reflexive_case.
Definition sym:=rule symmetric_case.
Definition trans:=rule transitive_case.
Print Assumptions rule.

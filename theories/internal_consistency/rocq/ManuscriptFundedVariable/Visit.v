(** Physical data shared by the surviving, selected and weakening branches. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedStructural Require Stage Envelope.
From ManuscriptFundedVariable Require View Selected Replay.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticIndexOffset ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.variable.
Section Site.
Context {G mode e v s a ps n g tape w m}(D:Stage.data G node mode e v s a ps n g tape w m).
Definition seen:=View.read G mode e w a(v 3)(Stage.syntax D).
Definition orig:=View.original G(e 1)(e 2)a(Stage.guard D).
Definition depth:=two_equal _ _ _ _ _ _ _ _ (and_left _ _ _ seen)(eq_reflexivity _ _)(and_left _ _ _ orig).
Definition context_row:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_left _ _ _(and_right _ _ _ seen))
 (and_left _ _ _(and_right _ _ _ orig)).
Definition old_lookup:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
 (and_left _ _ _(and_right _ _ _ seen))(eq_reflexivity _ _)(eq_reflexivity _ _)(and_right _ _ _(and_right _ _ _(and_right _ _ _ orig))).
Definition decoded:=Stage.decoded D(a 2)depth.
Definition number:=Stage.copy D Natural[a 4;a 5](and_left _ _ _(and_right _ _ _(and_right _ _ _ orig))).
Definition subject:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ seen))).
Definition classifier:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ seen))).
Definition replay h code j (pred:derives G(Eq(Succ h)s))(changed:derives G(Eq(w 16)(unary TVar code)))
 (idx:derives G(fact(e 6)(Succ(e 5))Natural[code;j]))(lookup:derives G(fact(e 6)(Succ(e 5))Lookup[w 3;j;w 17])):=
 Replay.from_lookup G mode e v s a ps w tape m h code j(Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.ready D)
 (Stage.fields D)(Stage.history D)seen(Stage.num D)(Stage.context_row D)orig(Depth.crossings decoded)(Stage.children D)pred changed idx lookup.
End Site.
Definition surviving (mode:bool):=forall G e v s a ps n g tape w m j,Stage.data G node mode e v s a ps n g tape w m->
 derives G(if mode then ArithmeticIndexBump.bump(w 5)j(a 5) else ArithmeticIndexOffset.offset(w 5)(w 4)(a 5)j)->
 derives G(fact(e 6)(Succ(e 5))Lookup[w 3;j;w 17]).
Definition selected:=forall G e v s a ps n g tape w m,Stage.data G node true e v s a ps n g tape w m->
 derives G(Eq(a 5)(w 5))->derives G(And(CutSpine.act_term false e Zero(w 5)(e 16)(w 4))
 (CutSpine.act_term false e Zero(w 5)(e 14)(w 17))).

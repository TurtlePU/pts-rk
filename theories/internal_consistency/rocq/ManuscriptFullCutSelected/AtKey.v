(** Install the cut observer at the already returned weak proof. The two
    Natural rows in a query identify its cutoff with the cut tape's depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticAdditionCancellation
 ArithmeticAdditionOrder ArithmeticEquality ArithmeticTypedSourceApplicationRules ArithmeticCallArguments
 ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds.
From ManuscriptFullCutSelected Require Agree Raised Write.
From ManuscriptFullCutSyntax Require Bank Leaves Donor.
From ManuscriptFullCutObserver Require Schema Tables.
From ManuscriptShiftSchema Require Query Models.
From ManuscriptShiftNodes Require Node Graph Space.
From ManuscriptShiftInduction Require Selected Emit.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags.
From ManuscriptFormationGraph Require CutClause CutRequests CutState RuleGraph.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedVariable Require Visit.
From ManuscriptFundedStructural Require Stage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation weak := ManuscriptShiftSchema.Schema.K.
Local Abbreviation var := (unary TVar).
Local Abbreviation key a ps := (Node.key SubjectTags.variable_case a ps).
Local Abbreviation label a := (RuleGraph.label RuleGraph.variable a).
Local Abbreviation target w := (tj(w 2)(w 3)(w 16)(w 17)).

Section VariableHit.
Context {G e v s a ps n g tape w m} (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:derives G(Eq(a 5)(w 5)))(arity:length ps=1)(bank:derives G(Tables.bank e)).
Context {q h:term}(stored:derives G(CutState.stored e(v 3)q h))
 (link:derives G(Selected.link weak e(e 9)(e 10)q(v 3))).

Lemma query b (fit:Schema.fits G e b)
 (asked:derives G(Schema.inputs e(key a ps)(label a)q(target w)b)):
 derives G(Schema.output e b).
Proof.
 pose(M:=Tables.weak _ _ bank). pose(geo:=Stage.geometry D).
 pose(orig:=and_right _ _ _(and_right _ _ _(Stage.setup D))).
 pose(head:=and_left _ _ _(and_right _ _ _(and_right _ _ _ geo))).
 pose(tree:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)head(and_left _ _ _ orig)).
 pose(out:=and_left _ _ _(and_right _ _ _(and_right _ _ _(Visit.seen D)))).
 pose(fresh:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)out(and_left _ _ _(and_right _ _ _ stored))).
 pose(proof:=Emit.link_eq G weak e _ _ q _ _ _ _ (eq_reflexivity _ _)head out link).
 pose(oldtags:=and_left _ _ _(and_right _ _ _(and_right _ _ _ asked))).
 pose(next:=and_right _ _ _(and_right _ _ _(and_right _ _ _ asked))).
 pose(right:=and_left _ _ _ next). pose(donor:=and_left _ _ _(and_right _ _ _ next)).
 pose(nums:=and_right _ _ _(and_right _ _ _ next)).
 pose(base:=and_left _ _ _ nums). pose(level:=and_left _ _ _(and_right _ _ _ nums)).
 pose(ask:=and_right _ _ _(and_right _ _ _ nums)).
 pose(n0:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (Stage.old D)(and_left _ _ _(Stage.roots D))base).
 pose(fields:=ArithmeticTypedSourceApplicationRules.tj_fields G _ _ _ _ _ _ _ _ (and_left _ _ _ asked)).
 pose(at_depth:=two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (fst fields))(eq_reflexivity _ _)level).
 pose(old_n:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (Stage.old D)(and_left _ _ _(Visit.orig D))at_depth).
 pose(physical:=Depth.alignment(Visit.decoded D)).
 assert(cutoff:derives G(Eq(w 5)(b 8))).
 { apply(ArithmeticAdditionCancellation.cancel_left G _ _ n).
   eapply ArithmeticEquality.transitivity.
   - apply(imp_elim _ _ _ (arithmetic G _ (successor_injective _ _))
        (ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ physical) old_n)).
   - apply ArithmeticEquality.addition_left,ArithmeticEquality.symmetry,n0. }
 pose(z:=Raised.subject D hit).
 pose(width:=ManuscriptFundedVariable.Donor.images _ _ (Stage.fees D)).
 pose(board:=transitive _ _ _ _ width(transitive _ _ _ _
   (ArithmeticTermTowerBounds.increasing 256 G(e 7))(Stage.price D))).
 pose(small:=right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _(Stage.same D))board).
 pose(mem:=Graph.from_edge G(e 1)(e 5)(e 6)_ _ _ _ _ _ _ _ (Models.graph _ _ M)(Models.room _ _ M)small z).
 pose(graph:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 pose(im:=Graph.copy _ _ _ _ _ _ _ _ _ _ _ _ mem(Stage.dest D)graph small z).
 pose(raw_edge:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)cutoff(eq_reflexivity _ _)(eq_reflexivity _ _)im).
 assert(kc:derives G(Le(Add Zero(e 9))(e 5))).
 { eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|].
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 tree)(Stage.wq D)). }
 pose(amt:=left_equality _ _ _ _ cutoff(transitive _ _ _ _ (Depth.crossings(Visit.decoded D))(Stage.wq D))).
 pose(picked:=Query.at_child G e _ _ _ _ _ _ _ _ _ _ Zero (b 8) _ _ _ _
  (imp_elim _ _ _ proof (TagPackets.typed_tj _ _ _ _ _))(Stage.wq D)tree fresh donor right raw_edge kc amt).
 pose(eq:=Agree.raised _ _ _ _ _ _ _ _ _ _ _ _ (Stage.old D)(Stage.dest D)M tree base donor picked ask).
 pose(owned:=Donor.frame G (e 1)(e 2)(e 21)(e 5)(e 6)(e 23)(e 24)(e 25)(e 26)
   (e 9)(e 12)(e 13)(e 16)(e 14)(b 16)(b 9)(b 14)(b 0)(b 8)(b 15)
   (Stage.old D)(Models.original _ _ M)(Stage.dest D)(Models.graph _ _ M)(Tables.raw _ _ bank)
   (Stage.wq D)(Tables.room _ _ bank)tree base donor level ask(fit 15 ltac:(lia))).
 pose(idx:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _
  (transitive _ _ _ _(Space.raw_room _ _ _)(Tables.room _ _ bank))(Stage.dest D)(Tables.raw _ _ bank)(Visit.number D)).
 pose(nm:=Write.name G (e 1)(e 21)a ps (b 10)(b 11) arity(Models.original _ _ M)oldtags).
 eapply Bank.endpoints;[exact nm|apply eq_reflexivity|].
 exact(Leaves.selected G _ _ _ _ _ _ _ _ owned(transitive _ _ _ _(Workspace.field _ _ _ _ _ 2(Visit.subject D))(Space.numeric _ _ _))
   idx (ArithmeticEquality.transitivity _ _ _ _ hit cutoff)eq).
Qed.
End VariableHit.
Print Assumptions query.

Theorem at_hit G e v s a ps n g tape w m q h
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit:derives G(Eq(a 5)(w 5)))(arity:length ps=1)(bank:derives G(Tables.bank e))
 (same_key:derives G(Eq(key a ps)(v 0)))(same_label:derives G(Eq(label a)(v 1)))
 (stored:derives G(CutState.stored e(v 3)q h))
 (link:derives G(Selected.link weak e(e 9)(e 10)q(v 3))):
 derives G(Selected.link Schema.K e(v 0)(v 1)q(v 3)).
Proof.
 pose(out:=and_left _ _ _(and_right _ _ _(and_right _ _ _(Visit.seen D)))).
 apply(Emit.link_eq G Schema.K e(key a ps)(label a)q(target w)_ _ _ same_key same_label
  (ArithmeticEquality.symmetry _ _ _ out)).
 assert(all:derives G(ManuscriptPassRounds.RoundLogic.call Schema.K[key a ps;label a;q;target w]e)).
 { apply Schema.put;intros J f move b fit asked.
   pose(d:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ move D).
   pose proof(move _ stored)as r;rewrite CutState.stored_ren in r.
   pose proof(move _ link)as l;rewrite Selected.link_ren in l.
   pose proof(move _ bank)as t;rewrite Tables.moved in t.
   unfold Node.key in asked;rewrite Emit.digit_ren,CutClause.label_ren,ArithmeticTypedSourceTreeViews.tj_rename in asked.
   refine(query d (move _ hit) _ t r l b fit asked);rewrite length_map;exact arity. }
 apply imp_intro,under,all.
Qed.
Print Assumptions at_hit.

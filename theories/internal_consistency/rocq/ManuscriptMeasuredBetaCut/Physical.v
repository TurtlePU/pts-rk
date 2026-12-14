(** Assemble the two literal rule-11 substitutions in the same live typing
    frame. The product-family child supplies the geometry of the board. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBetaCut Require Live Replay.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationGraph Require CutCodomain RuleGraph MeasuredRow.
From ManuscriptFormationHeight Require Original.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptFundedEntrance Require Original Root.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedSource Require Fees.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticClauseInvariant
 ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Definition family (a:env):=tj(a 3)(ext(a 1)(a 4))(a 5)(U(a 9)).
Definition body (a:env):=tj(a 3)(ext(a 1)(a 4))(a 6)(a 5).
Definition operand (a:env):=tj(a 0)(a 1)(a 7)(a 4).
Definition result (a:env):=tj(a 0)(a 1)(a 13)(a 12).
Definition bank W R c q (a:env) S H K:=Board.window W R c q(a 0)(a 1)(a 4)(a 3)(a 7)(a 5)(a 9)S H K.
Definition cuts W R (a:env):=And(row W R Substitute[Zero;a 7;a 6;a 13])(row W R Substitute[Zero;a 7;a 5;a 12]).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma entry G W R c q a S H K (e:=bank W R c q a S H K)
 (gd:derives G(RuleGraph.guard W R RuleGraph.beta a)):
 derives G(And(Original.data e(a 2)(a 11))(cuts W R a)).
Proof.
 unfold RuleGraph.guard in gd;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in gd.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in gd.
 unfold Original.data,cuts;repeat first[part gd|apply and_intro].
Qed.
Theorem height G a p0 p1 p2 q c
 (physical:derives G(Eq(RuleGraph.digit RuleGraph.beta a[p0;p1;p2;q])c)):
 le G(CutCodomain.root_cost q p2)c.
Proof.
 eapply right_equality;[exact physical|]. eapply transitive;[apply CutCodomain.fee|].
 exact(Recurrence.two G _ _ [p0;p1;p2;q] 3 2 q p2 q p2 eq_refl eq_refl(reflexive _ _)(reflexive _ _)).
Qed.

Theorem at_tables G W R c a p1 p2 q S H K (e:=bank W R c q a S H K)
 (raw:derives G(model W R(Succ W)))(tables:derives G(Three.models(Board.Q W c)(Board.V W c)(Board.U W)S H K))
 (source:derives G(Original.data e(a 2)(a 11)))(actions:derives G(cuts W R a))
 (fam:derives G(row W R Tree[p1;family a]))(typed:derives G(row W R Tree[p2;body a]))
 (arg:derives G(row W R Tree[q;operand a]))(paid:le G(CutCodomain.root_cost q p2)c):
 derives G(MeasuredRow.pack(Board.Q W c)S(Board.V W c)H(result a)c).
Proof.
 pose(board:=Board.from_tables G W R c q(a 0)(a 1)(a 4)(a 3)(a 7)(a 5)(a 9)p1 S H K raw arg fam tables).
 pose(setup:=Board.setup _ _ _ board). pose(geo:=Board.geometry _ _ _ board).
 assert(fees:derives G(Fees.conditions e))by exact(and_intro _ _ _ (Board.syntax_floor _ _ _ board)
   (and_intro _ _ _(Board.raw_floor _ _ _ board)(Board.offset_width _ _ _ board))).
 pose(ambient:=and_intro _ _ _ geo(and_intro _ _ _ fees(Inputs.put _ _ _ _ source))).
 pose(l:=Live.from_cuts G e p2(a 6)(a 5)(a 13)(a 12)(a 2)(a 11)setup geo fees source typed
   (and_left _ _ _ actions)(and_right _ _ _ actions)).
 pose(av:=and_left _ _ _ setup). pose(dm:=and_left _ _ _(and_right _ _ _ av)).
 assert(wq:le G W(e 5)).
 { eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|exact(Board.raw_floor _ _ _ board)]. }
 pose(ht:=ManuscriptFormationHeight.Original.from_tree G W R (e 3)(e 4)p2(body a)raw dm
   (ArithmeticTermTowerBounds.monotone 256 _ _ _ wq)typed).
 exact(Replay.run G e p2 p2 (body a)(result a)(Root.tape e)setup ambient typed ht paid
   (transitive _ _ _ _ (CutCodomain.below_charge G q p2)paid)(fst(fst l))(snd l)(snd(fst l))).
Qed.
Print Assumptions height.
Print Assumptions at_tables.

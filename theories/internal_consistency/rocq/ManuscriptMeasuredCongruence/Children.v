(** Two equality slots in source order. The shared child-list code leaves
    two successors up to the physical equality proof. *)
From Stdlib Require Import List Lia.
From SourceInduction Require PacketSchedule.
From ManuscriptMeasuredRules Require Ports.
From ManuscriptMeasuredCongruence Require Bank Board Rows.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph CutCollect CutEmit CutState CutRequests.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation root a p r:=(RuleGraph.digit node a[p;r]).
Definition child_height p r:=codes[p;r].
Lemma slots G p r: (le G p(child_height p r)*le G r(child_height p r))%type.
Proof. exact(RuleStorage.component [p;r] 0 G,RuleStorage.component [p;r] 1 G). Qed.
Lemma charge G a p r:le G(Succ(Succ(child_height p r)))(root a p r).
Proof.
 exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _
 (ArithmeticPairDeductions.right_bound G(RuleGraph.key node a)(child_height p r)))
 (ArithmeticPairDeductions.right_bound G(RuleGraph.label node a)(pair_term(RuleGraph.key node a)(child_height p r)))).
Qed.
Section Stage.
Context {G W R lo out a p r} (source:derives G(model W R(Succ W)))
 (parent:derives G(fact R(Succ W)Tree[root a p r;RuleGraph.label node a]))
 (gd:derives G(Rows.src W R a))(fund:derives G(Ports.ticket W R lo out node a[p;r])).
Definition height_room:le G(Succ(Succ(child_height p r)))lo:=
 transitive _ _ _ _(charge G a p r)(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 parent)(and_left _ _ _ fund)).
Definition operator_sides:derives G(Joint.sides lo p(a 0)(a 1)(a 6)(a 7)(pi(a 4)(a 5))):=
 Ports.sides G W R lo out node a[p;r]0 _ _ _ _ _ eq_refl ltac:(cbn;lia)eq_refl fund.
Definition operand_sides:derives G(Joint.sides lo r(a 0)(a 1)(a 8)(a 9)(a 4)):=
 Ports.sides G W R lo out node a[p;r]1 _ _ _ _ _ eq_refl ltac:(cbn;lia)eq_refl fund.
Context {e z dest} (D:Board.world G e z dest)(inc:le G lo z).
Local Notation t:=(child_height p r).
Definition srcwidth:=transitive _ _ _ _(and_left _ _ _ fund)inc.
Definition bounds i small live:=transitive _ _ _ _(Rows.bounded _ _ _ _ gd i small live)srcwidth.
Definition guards:=Carriers.guards G W R(e 5)(e 6)node a source(Board.raw _ _ _ _ D)
 (transitive _ _ _ _ srcwidth(snd(fst(Board.input _ _ _ _ D))))gd.
Definition height_fits:=transitive _ _ _ _ height_room inc.
Definition one_step:=ArithmeticCallBounds.forget_successor _ _ _ height_fits.
Definition child_fits:=ArithmeticCallBounds.forget_successor _ _ _ one_step.

Theorem application (right:bool) Y (fit:le G Y z)
 (cut:derives G(Rows.sub(e 5)(e 6)(Rows.arg a right)(a 5)Y)):
 derives G(CutState.answer e(tj(a 0)(a 1)(Rows.call a right)Y)(Succ t)).
Proof.
 set(u:=Rows.app a right Y).
 assert(local:Workspace.small G u(e 7)).
 { intros i;eapply transitive;[|exact(Board.loc D)].
   destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];unfold u,Rows.app;cbn[nth];
   first[exact fit|apply zero|apply bounds;lia|destruct right;apply bounds;lia|destruct i;apply zero]. }
 pose(O:=operator_sides);pose(U:=operand_sides).
 assert(left:derives G(Side.saved lo(tj(a 0)(a 1)(Rows.op a right)(pi(a 4)(a 5)))p))
 by(destruct right;[exact(and_right _ _ _ O)|exact(and_left _ _ _ O)]).
 assert(arg:derives G(Side.saved lo(tj(a 0)(a 1)(Rows.arg a right)(a 4))r))
 by(destruct right;[exact(and_right _ _ _ U)|exact(and_left _ _ _ U)]).
 pose(I:=Board.input _ _ _ _ D).
 assert(sm:Bank.inputs G e lo)by(exact((transitive _ _ _ _ inc(fst(fst I)),transitive _ _ _ _ inc(snd(fst I))),transitive _ _ _ _ inc(snd I))).
 pose(cap:=transitive _ _ _ _ child_fits(snd(fst I))).
 apply(CutEmit.replay G e RuleGraph.application u t (Succ t)(Board.tables D)local(reflexive _ _)
  (transitive _ _ _ _ one_step(Board.clock D))(Rows.application _ _ _ _ right Y guards cut)(eq_reflexivity _ _)).
 intros [|[|i]] j slot;try(destruct i;discriminate);inversion slot;subst.
 - exact(Bank.bring _ _ _ _ _ _ (Board.tables D)sm(fst(slots G p r))cap left).
 - exact(Bank.bring _ _ _ _ _ _ (Board.tables D)sm(snd(slots G p r))cap arg).
Qed.
End Stage.
Print Assumptions application.

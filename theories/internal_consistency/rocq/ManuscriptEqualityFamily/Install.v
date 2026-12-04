(** Install the two applications and convert the right classifier using the
    selected product components and the original argument equality. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Physical Guards Seed.
From ManuscriptMeasuredCongruence Require Input Board Bank Join Children Rows.
From ManuscriptMeasuredRules Require Ports.
From ManuscriptFormationGraph Require ProductRows RuleGraph CutState.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticSubstitutionScope ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation px:=Workspace.price.
Section Rules.
Context {G W R lo out a p q e z U P V H Y w} (D:Input.data G W R lo out a p q)
 (board:Board.world G e z out)(raw:derives G(model U P(Succ U)))(dim:derives G(Depth.model V H))
 (grow:le G lo U)(depth:le G V lo)(space:le G(px U)z)
 (parts:derives G(ProductRows.data(Physical.params U P V H a p)w))
 (cut:derives G(row U P Substitute[Zero;a 9;a 5;Y])).
Theorem from_rows:derives G(Input.result out a p q).
Proof.
 pose(fund:=Input.ticket D);pose(source:=Input.raw D);pose(parent:=Input.tree D);pose(gd:=Input.guard D).
 pose(wu:=transitive _ _ _ _ (and_left _ _ _ fund)grow).
 pose(uz:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G U)space).
 pose(lz:=transitive _ _ _ _ grow uz).
 pose(fields:=Board.input _ _ _ _ board).
 pose(uq:=transitive _ _ _ _ uz(snd(fst fields))).
 pose(request:=Carriers.guards _ _ _ _ _ _ _ source raw wu gd).
 pose(port:=Ports.child G W R lo out RuleGraph.application_eq a[p;q]1 eq_refl ltac:(cbn;lia)fund).
 pose(proof:=ArithmeticModelCarrier.original_fact G W U R P Tree[q;ej(a 0)(a 1)(a 8)(a 9)(a 4)]wu source raw(and_left _ _ _ port)).
 pose(sides:=Children.operand_sides fund).
 assert(rooms:Bank.inputs G e lo)by(exact((transitive _ _ _ _ lz(fst(fst fields)),transitive _ _ _ _ lz(snd(fst fields))),transitive _ _ _ _ lz(snd fields))).
 pose(key:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 parent)(and_left _ _ _ fund)).
 pose(tz:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticCallBounds.forget_successor _ _ _(Children.charge G a p q)))key).
 pose(cap:=transitive _ _ _ _ tz(snd(fst rooms))).
 pose(left:=Bank.bring _ _ _ _ _ _(Board.tables board)rooms(snd(Children.slots G p q))cap(and_left _ _ _ sides)).
 pose(right:=Bank.bring _ _ _ _ _ _(Board.tables board)rooms(snd(Children.slots G p q))cap(and_right _ _ _ sides)).
 pose(result:=Physical.at_rows raw dim request parts cut e q(Board.tables board)(transitive _ _ _ _ space(Board.loc board))
   (transitive _ _ _ _ depth(snd rooms))(transitive _ _ _ _ key(transitive _ _ _ _ lz(Board.clock board)))proof left right).
 pose(inputs:=Physical.inputs raw request parts cut).
 destruct inputs as [nd ctx next scA scB su sv al gr old fresh].
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs uq raw(Board.raw _ _ _ _ board)).
 assert(scroom:le G(ArithmeticScopeCarrier.scope_limit U)(e 5)).
 { eapply transitive;[|exact(transitive _ _ _ _ space(snd(fst fields)))].
   pose(fee:=Workspace.pay G(ArithmeticScopeCarrier.scope_limit(Var 0))(fun _=>U)U ltac:(vm_compute;lia)(fun _=>reflexive _ _)).
   rewrite ArithmeticScopeCarrier.scope_limit_subst in fee;exact fee. }
 pose(l:=ArithmeticSubstitutionScope.scope_substitute _ _ _ _ _ _ _ _ _ _ scroom raw(Board.raw _ _ _ _ board)
   (zero _ _)scB(copy _ _ sv)fresh).
 pose(r:=ArithmeticSubstitutionScope.scope_substitute _ _ _ _ _ _ _ _ _ _ scroom raw(Board.raw _ _ _ _ board)
   (zero _ _)scB(copy _ _ su)old).
 exact(Join.finish source parent gd fund board(transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ grow)space)
   Y(w 3)(w 5)(Physical.height p q)
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 cut)uz)(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 gr)uz)
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 gr)uz)(copy _ _ cut)l r(copy _ _ gr)
   (Physical.min_height G p q)(Physical.paid G a p q)result).
Qed.
End Rules.
Print Assumptions from_rows.

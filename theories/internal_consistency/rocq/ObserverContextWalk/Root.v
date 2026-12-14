(** The only pointwise action needed by the contextual induction is beta
    at the root, at the original substitution and the actual measured input. *)
From Stdlib Require Import List.
From ObserverContextWalk Require Export Frames.
From ManuscriptCostedContext Require Scratch.
From ManuscriptArithmeticTransport Require TraceActions.
From ObserverExpansion Require Rows.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation redex A b u:=(binary TApp(binary TLam A b)u).
Definition action (reverse:bool):=forall G W R V H U K X O Y J z N a E A b u y q d p k,
 derives G(model W R(Succ W))->derives G(ObservationProgram.model V R(Succ W)H)->derives G(CostProgram.model U K)->
 derives G(ObservationProgram.model X R(Succ W)O)->derives G(CostProgram.model Y J)->
 derives G(Le(Scratch.observer z N)X)->derives G(Le(Scratch.costs N)Y)->
 Rows.fits G z[Succ W;a;E;redex A b u;y]->derives G(fact R(Succ W) Substitute[Zero;u;b;y])->
 derives G(accepted V H U K true a E(TraceActions.choose reverse (redex A b u)y)q d p k)->derives G(Le k N)->
 derives G(BoundedPair.result X O Y J true a E(TraceActions.choose reverse y(redex A b u))q p k).
Lemma beta G e dir (root:action dir) a E A b u y q d p k (M:derives G(premises e))
 (S:derives G(fact(e 3)(raw_width e)Substitute[Zero;u;b;y]))(left:derives G(Le(redex A b u)(e 1)))(right:derives G(Le y(e 1)))
 (I:derives G(input e true a E(incoming dir(redex A b u)y)q d p k))(cap:derives G(Le k(e 13))):
 derives G(result e true a E(incoming dir y(redex A b u))q p k).
Proof.
 pose (fixed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 eapply(root G (e 4)(e 3)(e 5)(e 6)(e 7)(e 8)(e 9)(e 10)(e 11)(e 12)(external e)(e 13) a E A b u y q d p k);
 [take M|take M|take M|exact(and_left _ _ _ fixed)|exact(and_left _ _ _(and_right _ _ _ fixed))|take M|take (and_right _ _ _ fixed)| |exact S|exact I|exact cap].
 pose (O:=and_left _ _ _ I). cbn [Rows.fits];repeat split;first[exact tt|apply ArithmeticAdditionCancellation.extend_right|
 eapply transitive;[first[exact left|exact right]|apply step_fit]|eapply transitive;[apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 0 O)|exact(field_bound _ _ _ _ _ 1 O)]|apply old_fit]].
Qed.
Print Assumptions beta.

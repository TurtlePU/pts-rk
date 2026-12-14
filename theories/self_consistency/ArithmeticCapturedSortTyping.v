(** A projected sort body needs no recursive substitution. In the same small
    checker, both literal substitutions and readbacks identify their endpoints
    and the original sort rule retypes the result in the target context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticCapturedLowerEntry
 ArithmeticFusedSpineSortResult ArithmeticTypedSourceLeafPackets ArithmeticTypingLeafValues ArithmeticTypingContext ArithmeticSortEndpointTyping ArithmeticOperationLeaves ArithmeticRigidReadback ArithmeticFusedCompactVariableOrigin ArithmeticNeutralClassifierReadback
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFactTransport ArithmeticSourceBetaSort ArithmeticCapturedIntermediate ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint.
Module ArithmeticCapturedSortTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation base:=(srt(nc 0)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pair Q n a b z x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z x h).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition fixed G Q n a b z x h c (M:derives G (conditions Q))(H:derives G (pair Q n a b z x h))(E:derives G (Eq b (srt c))):derives G (Eq (srt c) z).
Proof.
 assert (R:derives G (raw Q Substitute [Zero;a;srt c;x])) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact H];eqs).
 pose proof (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ M) R) as e.
 eapply (ArithmeticRigidReadback.leaf G false);[exact (normal_model _ _ M)|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact H];eqs].
Qed.
Theorem sort G Q v s b x h y j a (M:derives G (conditions Q))(SW:derives G (Le (it 3413 v)(syntax_bound Q)))(NW:derives G (Le (it 3413 v)(normal_bound Q)))
 (D:derives G (Le (s 0) v))(C:derives G (Le (s 1) v))(U:derives G (Le (s 5)(it 301 v)))
 (E:derives G (Eq b (srt a)))(R:derives G (row Q s b x h y j)):derives G (ty Q (s 0)(s 1)(s 5)(s 6)).
Proof.
 assert (T:derives G (ty Q (Succ(s 0))(xt(s 1)(s 3))(srt a)(s 4))) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R))))];eqs).
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ M) T) as B.
 pose proof (fixed G Q (s 0)(s 2) b (s 5) x h a M ltac:(near R) E) as eu.
 pose proof (fixed G Q (s 0)(s 2)(s 4)(s 6) y j (nc 0) M ltac:(near R) (symmetry _ _ _ B)) as ez.
 assert (sa:derives G (Le a (it 301 v))) by (eapply transitive;[unfold srt,unary;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact eu|exact U]]).
 assert (fund:derives G (ArithmeticFusedSpineSortResult.room Q Q (s 0)(s 1) a)).
 { eapply (ArithmeticSortEndpointTyping.funding G Q Q (it 301 v));[exact M|exact M| | |eapply transitive;[exact D|apply ArithmeticTermTowerBounds.increasing]|eapply transitive;[exact C|apply ArithmeticTermTowerBounds.increasing]|exact sa]. all:
   rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 3413);lia|first [exact SW|exact NW]]. }
 assert (wf:derives G (ArithmeticTypedSourceLeafPackets.wf Q (s 0)(s 1))) by (eapply (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ (s 2)(s 3));[exact (normal_model _ _ M)|near R]).
 pose proof (ArithmeticSortEndpointTyping.any_context _ _ _ _ _ _ _ _ _ fund wf T) as value.
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact value];eqs.
Qed.
End ArithmeticCapturedSortTyping.
Print Assumptions ArithmeticCapturedSortTyping.sort.

(** Follow physical source children from one initial root. A lambda or product
    rank may be decoded in a later raw model; both grade codes must be the
    very fields stored in the selected source node. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticElaboration Require Import PhysicalOccurrence OriginalRowRanks.
From ManuscriptArithmeticDecoration Require Import SubjectTags RuleStorage.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticOrderDeductions ArithmeticCallBounds
 ArithmeticSuccessorDeductions ArithmeticMaximumFunctionality ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation left_fit G a b W price:=(transitive G a _ W
 (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.left_bound G a b)) price).
Local Abbreviation right_fit G a b W price:=(transitive G b _ W
 (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G a b)) price).

Lemma slot G W C : forall cells i, i<length cells ->
 derives G(occurs W C (codes cells))->derives G(Le(codes cells)W)->
 derives G(occurs W C (nth i cells Zero)).
Proof.
 induction cells as [|x cells IH];intros [|i] index current room;cbn in index;try lia.
 - exact(and_left _ _ _ (children _ _ _ _ _ current room)).
 - eapply IH;[lia|exact(and_right _ _ _ (children _ _ _ _ _ current room))|exact(right_fit _ _ _ _ room)].
Qed.
Theorem physical_child G W C k a i (ok:i<kids k)
 (current:derives G(occurs W C(node k a))) (room:derives G(Le(node k a)W)):
 derives G(occurs W C(a(S(fields k)+i))).
Proof.
 pose(first:=and_right _ _ _ (children _ _ _ _ _ current room)).
 pose(second:=and_right _ _ _ (children _ _ _ _ _ first (right_fit _ _ _ _ room))).
 rewrite <-(RuleStorage.slot a (kids k) (S(fields k)) i ok).
 eapply slot;[now rewrite length_map,length_seq|exact second|exact(right_fit _ _ _ _ (right_fit _ _ _ _ room))].
Qed.
Lemma strict_parameter G k a i (valid:i<fields k):derives G(Le(Succ(a(1+i)))(node k a)).
Proof.
 rewrite <-(RuleStorage.slot a (fields k) 1 i valid).
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component|].
 unfold node;eapply transitive;[apply ArithmeticPairDeductions.right_bound|].
 eapply transitive;apply ArithmeticCallBounds.forget_successor;
 first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound].
Qed.
Definition graded (lambda:bool):=if lambda then lambda_case else product_case.
Definition first_grade (lambda:bool):=if lambda then 6 else 5.
Theorem marker G W R V S C k z i j r (inference:bool)
 (source:derives G(fact R(Succ W)Tree[C;k])) (selected:derives G(occurs W C(node(graded inference)z)))
 (there:derives G(fact R(Succ W)Tree[node(graded inference)z;z 0]))
 (later:derives G(model V S(Succ V)))
 (one:derives G(fact S(Succ V)Natural[z(first_grade inference);i]))
 (two:derives G(fact S(Succ V)Natural[z(Datatypes.S(first_grade inference));j]))
 (mx:derives G(fact S(Succ V)Maximum[Succ i;j;r])):derives G(Le r C).
Proof.
 assert(node_cap:derives G(Le(node(graded inference)z)C)).
 { eapply below_root;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 source)|
   apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 there)|exact selected]. }
 eapply transitive;[|exact node_cap].
 destruct inference;cbn[graded first_grade] in *.
 all:eapply OriginalRowRanks.maximum;[exact later|exact one|exact two|exact mx| |];
 first[exact(strict_parameter _ lambda_case z 5 ltac:(cbn;lia))|exact(strict_parameter _ product_case z 4 ltac:(cbn;lia))|
 apply ArithmeticCallBounds.forget_successor;first[exact(strict_parameter _ lambda_case z 6 ltac:(cbn;lia))|exact(strict_parameter _ product_case z 5 ltac:(cbn;lia))]].
Qed.
Print Assumptions physical_child.
Print Assumptions marker.

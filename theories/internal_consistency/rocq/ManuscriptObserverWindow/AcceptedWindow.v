(** Reuse both tables at a common structural ceiling. The four witness
    fields q,d,p,k survive exactly, including in the list case. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import Envelope.
From ManuscriptObserverWindow Require TreeWindow CostWindow.
From ObserverExpansion Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition fields external n:=Add external(output_field n).
Definition observation_width external n:=TreeWindow.width(fields external n).
Definition cost_width:=CostWindow.width.
Theorem copy G R m V H U K X O Y T z n b a E s q d p k
 (old:derives G(ObservationProgram.model V R m H))(weight:derives G(CostProgram.model U K))
 (new:derives G(ObservationProgram.model X R m O))(target:derives G(CostProgram.model Y T))
 (ext:Rows.fits G z[m;a;E;s])(bound:derives G(Le k n))
 (space:derives G(Le(observation_width z n)X))(room:derives G(Le(cost_width n)Y))
 (P:derives G(accepted V H U K b a E s q d p k)):
 derives G(accepted X O Y T b a E s q d p k).
Proof.
 pose proof(and_right _ _ _ P) as paid.
 pose proof(weight_bounds _ _ _ _ _ _ _ _ weight paid) as F.
 pose proof(transitive _ _ _ _(and_left _ _ _(and_right _ _ _ F))bound) as pk.
 pose proof(accepted_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ weight P) as bounds.
 assert(cost_field:forall x r,derives G(Le x(code_limit b r))->derives G(Le r n)->derives G(Le x(fields z n))).
 { intros x r B N;eapply transitive;[exact B|];eapply transitive;[apply common_limit,N|apply ArithmeticDigitBounds.extend_left]. }
 assert(syntax_field:forall i,derives G(Le(nth i[m;a;E;s]Zero)(fields z n))).
 { intros i;eapply transitive;[apply Rows.field_at,ext|apply ArithmeticAdditionCancellation.extend_right]. }
 apply and_intro.
 - eapply (TreeWindow.same_witness _ _ _ _ _ _ _ (fields z n) b);[exact old|exact new|exact(syntax_field 0)|exact space| |exact(and_left _ _ _ P)].
   cbn [Rows.fits];repeat split;first[exact tt|exact(syntax_field 1)|exact(syntax_field 2)|exact(syntax_field 3)|
    exact(cost_field q p(and_left _ _ _(and_right _ _ _ bounds))pk)|exact(cost_field d k(and_right _ _ _(and_right _ _ _ bounds))bound)].
 - exact(CostWindow.same_cost _ _ _ _ _ _ _ _ _ _ _ weight target room paid bound).
Qed.
Print Assumptions copy.

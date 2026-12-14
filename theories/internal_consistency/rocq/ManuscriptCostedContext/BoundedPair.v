(** The bounded return value of a single contextual action on a tree or
    argument list, carrying the very same token and its original mass. *)
From Stdlib Require Import List Lia.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticTransport Require BoundedObservation.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation price:=ArithmeticEnvelope.price.
Definition result X O Y K b a E t q p k:=ArithmeticBoundedQuantifierBlocks.exists_block 2 Y
 (And(accepted(up 2 X)(up 2 O)(up 2 Y)(up 2 K)b(up 2 a)(up 2 E)(up 2 t)(up 2 q)(Var 1)(up 2 p)(Var 0))
 (Le(Var 0)(price(up 2 k)))).
Lemma accepted_ren X O Y K b a E t q d p k f:rename_formula f(accepted X O Y K b a E t q d p k)=
 accepted(rn f X)(rn f O)(rn f Y)(rn f K)b(rn f a)(rn f E)(rn f t)(rn f q)(rn f d)(rn f p)(rn f k).
Proof. unfold accepted,ask,wt;cbn[rename_formula fst snd];rewrite !fact_rename;reflexivity. Qed.
Lemma accepted_sub X O Y K b a E t q d p k f:subst_formula f(accepted X O Y K b a E t q d p k)=
 accepted(st f X)(st f O)(st f Y)(st f K)b(st f a)(st f E)(st f t)(st f q)(st f d)(st f p)(st f k).
Proof. unfold accepted,ask,wt;cbn[subst_formula fst snd];rewrite !fact_subst;reflexivity. Qed.
Lemma result_ren X O Y K b a E t q p k f:rename_formula f(result X O Y K b a E t q p k)=
 result(rn f X)(rn f O)(rn f Y)(rn f K)b(rn f a)(rn f E)(rn f t)(rn f q)(rn f p)(rn f k).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn[rename_formula];rewrite accepted_ren.
 change (rn _ (price(up 2 k))) with (price(rn(ArithmeticClauseRenaming.ArithmeticClauseRenaming.lift_many 2 f)(up 2 k))).
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub X O Y K b a E t q p k f:subst_formula f(result X O Y K b a E t q p k)=
 result(st f X)(st f O)(st f Y)(st f K)b(st f a)(st f E)(st f t)(st f q)(st f p)(st f k).
Proof. unfold result;rewrite BoundedObservation.block_sub;cbn[subst_formula];rewrite accepted_sub.
 change (st _ (price(up 2 k))) with (price(st(ArithmeticGroundHornSyntax.lifts 2 f)(up 2 k))).
 rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma small X O Y K b a E t q p k:bounded(result X O Y K b a E t q p k).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold accepted,ask,wt;cbn[fst snd];
 repeat first[apply fact_bounded|apply bounded_and|apply bounded_le]. Qed.
Lemma put G X O Y K b a E t q d p h k (P:derives G(accepted X O Y K b a E t q d p h))
 (B:derives G(Le h(price k))):derives G(result X O Y K b a E t q p k).
Proof.
 unfold result;eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>nth i[h;d]Zero)).
 - pose proof(and_right _ _ _ P) as W;intros [|[|i]] L;try lia;apply ArithmeticDiscreteOrder.reflects;
   [exact(field_bound _ _ _ _ _ 3 W)|exact(field_bound _ _ _ _ _ 1 W)].
 - cbn[subst_formula];rewrite accepted_sub;apply and_intro.
   + rewrite !ArithmeticLocalAssignments.assign_up;exact P.
   + lazymatch goal with |-derives _ (Le _ (st ?s _))=>change (derives G(Le h(price(st s(up 2 k))))) end.
     rewrite ArithmeticLocalAssignments.assign_up;exact B.
Qed.
Lemma view G X O Y K b a E t q p k Z (P:derives G(result X O Y K b a E t q p k))
 (use:forall J f d h,mv G J f->derives J(accepted(rn f X)(rn f O)(rn f Y)(rn f K)b(rn f a)(rn f E)(rn f t)(rn f q)d(rn f p)h)->
 derives J(Le h(price(rn f k)))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact P]. apply(use _ (fun i=>2+i)(Var 1)(Var 0));
 [intros A F;apply under,ArithmeticBoundedQuantifierBlocks.push,F|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Print Assumptions put.

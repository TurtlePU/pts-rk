(** Store the oriented original beta step on the exact Church erasures.
    Once the erased substitution is in the receiving original service,
    the two scopes, the annotation and the certificate price are internal. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require BetaSites LogicalCases.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation rn:=rename_term.
Local Abbreviation red:=SignedRows.redex.

Theorem store G e U P V H n b u t h v a w y (old:derives G(tables e))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model V P(Succ U)H))
 (inc:derives G(Le(e 2)U))(priced:derives G(Le(BetaSites.room U)V))
 (L:derives G(BetaSites.data e n b u t h v a w))
 (sub:derives G(fact P(Succ U)Substitute[Zero;w;a;y])):
 derives G(answer V H V n t y).
Proof.
 pose (body:=and_left _ _ _ L). pose (arg:=and_left _ _ _ (and_right _ _ _ L)).
 pose (fields:=and_right _ _ _ (and_right _ _ _ L)).
 pose (raw:=and_left _ _ _ (and_right _ _ _ old)).
 pose (transfer:=fun xs => ArithmeticModelCarrier.original_fact G (e 2) U (e 3) P Scope xs inc raw dst).
 pose (ann:=transfer _ (and_left _ _ _ fields)).
 pose (bsc:=transfer _ (LogicalCases.syntax _ _ _ _ _ _ body)).
 pose (usc:=transfer _ (LogicalCases.syntax _ _ _ _ _ _ arg)).
 pose (cost:=BetaSites.funded G U n a w y (Payment.within _ _ _ _ _ 0 ann)
   (Payment.within _ _ _ _ _ 2 sub) (Payment.within _ _ _ _ _ 1 sub) (Payment.within _ _ _ _ _ 3 sub)).
 pose (cert:=SignedRows.beta G V P (Succ U) H n dummy a w y six ann bsc usc sub
  (ArithmeticOrderDeductions.transitive _ _ _ _ cost priced)).
 apply (Sites.put _ _ _ _ _ _ _ _ (Payment.within _ _ _ _ _ 1 cert)).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact (and_right _ _ _ fields)|apply eq_reflexivity|exact cert].
Qed.
Print Assumptions store.

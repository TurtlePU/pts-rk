(** Eliminate both selected child keys in the same context. Each key
    still carries its own paired typing row and its numerical bound. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptOperandWeakening Require Result.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedRecursive Require Step.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation limit d h := (Double.ceiling (ManuscriptRetainedBudget.Budget.height d h)).

Theorem use_both G p xf wf xu wu d h Z
 (operator:derives G (Step.selected p xf wf d h))
 (operand:derives G (Step.selected p xu wu d h))
 (use:forall J f, moves G J f -> forall cf cu,
   derives J (Step.pair (act f p) (act f xf) (act f wf) cf) ->
   derives J (Step.pair (act f p) (act f xu) (act f wu) cu) ->
   derives J (Le cf (limit (rn f d) (rn f h))) ->
   derives J (Le cu (limit (rn f d) (rn f h))) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply (Step.read _ _ _ _ _ _ _ operator); intros J f m cf fn fc.
 pose proof (m _ operand) as other; rewrite Step.selected_ren in other.
 eapply (Step.read _ _ _ _ _ _ _ other); intros I g mv cu arg ac.
 pose proof (mv _ fn) as fn'; unfold Step.pair, mapped in fn',arg.
 rewrite Result.pair_ren in fn'; rewrite !ArithmeticEquality.rename_term_comp in fn',arg.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) (rn g cf) cu).
 - exact fn'.
 - exact arg.
 - pose proof (mv _ fc) as cost; cbn [rename_formula] in cost.
   unfold Double.ceiling,ManuscriptRetainedBudget.Budget.height in cost; cbn [rename_term] in cost.
   rewrite !ArithmeticEquality.rename_term_comp in cost; exact cost.
 - rewrite !ArithmeticEquality.rename_term_comp in ac; exact ac.
Qed.
Print Assumptions use_both.

(** Keep the selected endpoint and signed key when spending a larger ticket. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPricedSubject Require Result.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma allow G V H n s l x b B (row:derives G(Result.result V H n s l x b))
 (paid:derives G(Le b B)):derives G(Result.result V H n s l x B).
Proof.
 eapply(Result.read _ _ _ _ _ _ _ _ _ row);intros J f m y old new key.
 rewrite Result.result_ren.
 apply(Result.put _ _ _ _ _ _ _ _ y old new).
 eapply(Endpoint.open_answer _ _ _ _ _ _ _ _ key);intros I j move k price tree.
 rewrite Endpoint.answer_ren;apply(ManuscriptPricedLift.Endpoint.put _ _ _ _ _ _ _ k);[|exact tree].
 exact(transitive _ _ _ _ price(move _ (m _ paid))).
Qed.
Print Assumptions allow.

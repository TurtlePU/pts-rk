(** Perform the sixth physical case, then specialize bounded induction to all
    six original typing rows at a reached deletion request. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptDeletionConversion Require Assemble.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptConversionBranch Require Branch.
From ManuscriptConversionWalk Require Dispatch Child Cases.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.

Lemma at_conversion:Dispatch.branch conversion.
Proof.
 intros G p a w d h r site pr extra room kids raw ih.
 eapply (ManuscriptConversionBranch.Branch.at_site G p a w r d h site pr extra kids).
 exact (Child.at_site G p a w r d (ih 0 _ eq_refl) room).
Qed.

Theorem run G p x w d h r (site:Reached.site G p x w) (price:Step.prices G p x w d h)
 (extra:derives G(Reserve.extra w r d h)) (room:derives G(Le(p 21)(p 25))):
 derives G(Step.selected p x w d h).
Proof. exact(Cases.induction at_conversion _ _ _ _ _ _ _ site price extra room). Qed.
Print Assumptions at_conversion.
Print Assumptions run.

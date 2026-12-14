(** Price the written product equality from the physical operator and
    its caller's full product. No erased field needs a separate ticket. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPricedErasure Require Price Erasure.
From ManuscriptPricedSpine Require ProductPath.
From ManuscriptHitCommon Require Edge.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition height h:=Storage.steps 7(Price.height h).
Theorem key G U P K n T y key p h (raw:derives G(model U P(Succ U)))
 (six:derives G(TypingProgram.model U P(Succ U)K))(caller:derives G(Edge.code U K n T y))
 (shape:derives G(ProductPath.source key y p))(ks:derives G(Le key(Double.ceiling h)))(ts:derives G(Le T(Double.ceiling h))):
 derives G(Le p(Double.ceiling(height h))).
Proof.
 exact(ProductPath.price _ _ _ _ _ _ _ _ _ _ _ six caller shape
 (transitive _ _ _ _ ks(Double.mono _ _ _(Price.below G h)))(Erasure.bound _ _ _ _ _ _ _ _ _ raw six caller ts)).
Qed.
Print Assumptions key.

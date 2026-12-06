(** Open both physical child answers before choosing either application writer. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveRouting Require HitTyping Principal.
From ManuscriptHitCommon Require Edge.
From ManuscriptOuterWalk Require Answer.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition fn (e a t:env):=Answer.result e(a 0)(a 1)(a 2)(a 9)(a 7)(t 2)(t 3)(HitTyping.product a)(a 13).
Definition arg (e a t:env):=Answer.result e(a 0)(a 1)(a 2)(a 10)(a 8)(t 4)(t 5)(a 5)(a 11).
Definition left (e a t:env):=Answer.rows e(a 0)(a 1)(a 2)(a 9)(a 7)(t 2)(t 3)(HitTyping.product a)(a 13).
Definition right (e a t:env):=Answer.rows e(a 0)(a 1)(a 2)(a 10)(a 8)(t 4)(t 5)(a 5)(a 11).
Lemma rows_ren e n D E old s x y T g q l r ep f:
 rename_formula f(Answer.rows e n D E old s x y T g q l r ep)=
 Answer.rows(act f e)(rn f n)(rn f D)(rn f E)(rn f old)(rn f s)(rn f x)(rn f y)(rn f T)(rn f g)
 (rn f q)(rn f l)(rn f r)(rn f ep).
Proof.
 unfold Answer.rows,HitTyping.pair,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed,
 Edge.rows,Edge.code,Edge.tree;cbn [rename_formula];rewrite !fact_rename;reflexivity.
Qed.
Theorem read G e a t Z(op:derives G(fn e a t))(u:derives G(arg e a t))
 (use:forall J f,TypingViews.moves G J f->forall cf l g ef cu v b eu,
 derives J(left(act f e)(act f a)(act f t)cf l g ef)->
 derives J(right(act f e)(act f a)(act f t)cu v b eu)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ _ op);intros J f m cf l g ef lhs.
 pose proof(m _ u)as other;unfold arg in other;rewrite Answer.result_ren in other.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ _ other);intros I j mv cu v b eu rhs.
 pose proof(mv _ lhs)as old;rewrite rows_ren in old.
 rewrite !ArithmeticEquality.rename_term_comp in old,rhs;rewrite Principal.product_ren in old.
 unfold Answer.rows,HitTyping.pair,mapped in old,rhs;rewrite !ArithmeticEquality.rename_term_comp in old,rhs.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)
 (rn j cf)(rn j l)(rn j g)(rn j ef)cu v b eu old rhs).
Qed.
Print Assumptions read.

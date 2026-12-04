(** Open two recursive answers together. The children may have distinct
    depths, cutoffs and replacement operands. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticDomainSyntax ArithmeticEquality ArithmeticSourceStageSelection.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites Answer AnswerViews.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Theorem read_two G W R V H n k w a t m i v b u Z
 (p:derives G(result W R V H n k w a t))(q:derives G(result W R V H m i v b u))
 (use:forall J f x y,moves G J f->
 derives J(sub(rn f W)(rn f R)(rn f k)(rn f w)(rn f a)x)->
 derives J(erases(rn f V)(rn f H)(rn f n)(rn f t)x)->
 derives J(sub(rn f W)(rn f R)(rn f i)(rn f v)(rn f b)y)->
 derives J(erases(rn f V)(rn f H)(rn f m)(rn f u)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ p);intros J f x mv sx cx.
 pose proof(mv _ q)as right;rewrite result_ren in right.
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ right);intros I g y mg sy cy.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ sx)as l;rewrite sub_ren in l.
 pose proof(mg _ cx)as c;rewrite erases_ren in c.
 repeat rewrite ArithmeticEquality.rename_term_comp in l;repeat rewrite ArithmeticEquality.rename_term_comp in c;
 repeat rewrite ArithmeticEquality.rename_term_comp in sy;repeat rewrite ArithmeticEquality.rename_term_comp in cy.
 apply(use I (fun j=>g(f j))(rn g x)y(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)l c sy cy).
Qed.

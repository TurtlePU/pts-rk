(** Open the substitution on the actual redex. The body's replacement is
    the Shift witness inside that same substitution on the lambda. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticDomainSyntax
 ArithmeticEquality ArithmeticSourceStageSelection.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptErasureSubstitute Require FullNodes RawWrites.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub C S k z t x:=(fact S(Succ C)Substitute[k;z;t;x]).
Theorem expose G C S k z A b u x Z (raw:derives G(model C S(Succ C)))(left:derives G(sub C S k z(SignedRows.redex A b u)x))
 (use:forall J f,moves G J f->forall ar br ur l,
  derives J(Eq(rn f x)(SignedRows.redex ar br ur))->
  derives J(fact(rn f S)(Succ(rn f C))Shift[Zero;rn f z;l])->
  derives J(sub(rn f C)(rn f S)(rn f k)(rn f z)(rn f A)ar)->
  derives J(sub(rn f C)(rn f S)(Succ(rn f k))l(rn f b)br)->
  derives J(sub(rn f C)(rn f S)(rn f k)(rn f z)(rn f u)ur)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(FullNodes.application G C S k z(lam A b)u x _ raw left).
 intros J f fn ur m top lhs rhs.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 unfold lam in lhs;rewrite ArithmeticBinaryConstructors.binary_rename in lhs.
 eapply(FullNodes.inspect J ArithmeticBinaryConstructors.LamNode(rn f C)(rn f S)(rn f k)(rn f z)
  (rn f A)(rn f b)fn _ src lhs).
 intros I g ar br l mv fn_shape lift annotation body.
 pose proof(mv _ top)as whole;cbn [rename_formula]in whole;unfold ap in whole;
 rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in whole.
 pose proof(mv _ rhs)as operand;unfold RawWrites.sub,RawWrites.original in operand;rewrite fact_rename in operand;cbn [map rename_term]in operand.
 cbn [ArithmeticBinaryConstructors.next] in body.
 rewrite !rename_term_comp in lift. rewrite !rename_term_comp in annotation.
 rewrite !rename_term_comp in body. rewrite !rename_term_comp in operand.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) ar br (rn g ur)l).
 - eapply transitivity;[exact whole|apply ArithmeticBinaryConstructors.binary_equal;[exact fn_shape|apply eq_reflexivity]].
 - exact lift.
 - exact annotation.
 - exact body.
 - exact operand.
Qed.
Print Assumptions expose.

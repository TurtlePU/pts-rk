(** Specialize the structural induction to the three implemented cases.
    Additional funding facts may be carried unchanged through every child. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services Rules.
From ManuscriptDeletionWalk Require Sort VariableRule LambdaRule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition setup C:=And(fixed Var)C.
Lemma with_funding C k (handler:branch(fixed Var)k):branch(setup C)k.
Proof. intros G p a w s;apply handler;exact(and_left G (subst_formula p(fixed Var)) (subst_formula p C)s). Qed.
Theorem run C (binder:LambdaRule.access C)
 (product:branch(setup C)ax_pi)(app:branch(setup C)elim_app)(conv:branch(setup C)conversion)
 G p x (six:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (env:derives G(fixed p))(fund:derives G(subst_formula p C))(cert:derives G(TypingInduction.judgment p x)):
 derives G(goal p x).
Proof.
 refine(Rules.run(setup C) _ G p x six _ cert).
 - intros k h;destruct k;cbn in h;try solve[exfalso;intuition discriminate].
   + exact(with_funding C _ Sort.deduct).
   + exact(with_funding C _ VariableRule.deduct).
   + exact product.
   + exact(LambdaRule.deduct C binder).
   + exact app.
   + exact conv.
 - change(derives G(And(subst_formula p(fixed Var))(subst_formula p C)));rewrite fixed_sub;exact(and_intro _ _ _ env fund).
Qed.
Print Assumptions run.

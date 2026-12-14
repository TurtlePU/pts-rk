(** Six-rule deletion on the exact input certificate. The guard follows
    the reachable request across every child in the object-EA induction. *)
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptDeletionReach Require Request Leaf.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachJoins Require AppJoin ConvJoin.
From ManuscriptReachInduction Require State Lambda.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem run G p next x (tables:Prepared.bank G p next)
 (layout:derives G(Geometry.frame p))
 (old:derives G(TypingInduction.judgment p x)):
 derives G(Request.goal State.formula p x).
Proof.
 pose(C:=Geometry.frame Var).
 eapply(Leaf.run State.formula C State.small (State.live C ax_pi) Lambda.deduct
   (AppJoin.deduct State.formula C State.step(State.live C elim_app))
   (ConvJoin.deduct State.formula C State.step(State.live C conversion))).
 - exact(Prepared.old_six _ _ _ tables).
 - exact(Prepared.fixed _ _ _ tables).
 - exact(Prepared.ready _ _ _ tables).
 - exact(Prepared.widths _ _ _ tables).
 - unfold C;rewrite Geometry.frame_sub;exact layout.
 - exact old.
Qed.

Theorem at_request G p next x w (tables:Prepared.bank G p next)
 (layout:derives G(Geometry.frame p))(old:derives G(TypingInduction.judgment p x))
 (zero:derives G(Eq(w 0)Zero))(fit:forall i,i<16 -> derives G(Le(w i)(p 25)))
 (reached:derives G(Request.test State.formula p x w))
 (input:derives G(Invariant.inputs p x w)):derives G(Invariant.answer p x w).
Proof. exact(Request.invoke _ _ _ _ _ (run _ _ _ _ tables layout old)zero fit reached input). Qed.
Print Assumptions run.
Print Assumptions at_request.

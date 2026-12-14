(** Enter a physical abstraction using the big-bank reachable request.
    The client chooses its own body result after inspecting the real rows. *)
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptCompactBinder Require Lambda Branch.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptDeletionReach Require Request.
From ManuscriptDeletionJoint Require Six.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachAbstraction Require Step.
From ManuscriptReachInduction Require State Lambda.
From ManuscriptRetainedEntry Require View Raised.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation act f:=(mapped(rename_term f)).
Definition ambient:=Six.setup(Geometry.frame Var).
Theorem inspected G p a w t Z (fund:derives G(subst_formula p ambient))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(data:LambdaRule.packet G p a w)
 (reached:derives G(Request.test State.formula p(coords intro_lam a)w))
 (sh:derives G(shapes a w t))(wire:derives G(wires p a w t))(phys:derives G(shifts p a w t))
 (go:View.receive G p a w Z):derives G Z.
Proof.
 eapply(ManuscriptReachInduction.Lambda.access G p a w t Z fund old data reached sh wire phys).
 intros J f m d loc guard.
 pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w);pose(tt:=classified(act f t)(d 5)).
 pose(packet:=LambdaRule.move _ _ _ _ _ _ m data).
 destruct packet as [[[[env0 par]rank] child]fits].
 pose proof(m _ sh)as shape;rewrite shapes_ren in shape.
 pose proof(m _ wire)as wr;rewrite wires_ren in wr.
 pose proof(m _ phys)as ph;rewrite Branch.physical_ren in ph.
 destruct loc as [site raw six declared shifted paid ur xr yr].
 destruct(ManuscriptCompactBinder.Lambda.prepare J pp aa ww tt(d 6)(d 0)(d 1)(d 2)(d 3)(d 4)
      env0 par shape rank wr ph fits site raw six declared shifted paid ur xr yr) as [[ctx raised] visible].
 exact(Raised.open_child J pp aa ww tt _ (LambdaRule.move _ _ _ _ _ _ m data)
   shape wr ph shifted ctx raised guard visible (View.move _ _ _ _ _ _ _ m go)).
Qed.

Theorem from_packet G p a w Z (fund:derives G(subst_formula p ambient))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(data:LambdaRule.packet G p a w)
 (reached:derives G(Request.test State.formula p(coords intro_lam a)w))
 (use:forall J f,moves G J f->forall t,View.data J(act f p)(act f a)(act f w)t->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 assert(go:View.receive G p a w Z).
 { intros J f m t v;exact(use J f m t(View.Data _ _ _ _ _ (LambdaRule.move _ _ _ _ _ _ m data)v)). }
 destruct data as [[[[env0 par]rank]child]fits].
 eapply(AbstractionView.inspect G p a w Z env0(and_left _ _ _ par));intros J f m t sh wire phys.
 pose proof(m _ old)as src;rewrite model_ren in src.
 pose proof(m _ fund)as ambient0;rewrite ArithmeticFormulaActions.rename_subst_formula in ambient0.
 exact(inspected J(act f p)(act f a)(act f w)t _ ambient0 src
  (LambdaRule.move G J p a w f m (env0,par,rank,child,fits))
  (Step.move_guard _ _ _ _ _ _ _ m reached)sh wire phys(View.move _ _ _ _ _ _ _ m go)).
Qed.
Print Assumptions from_packet.

(** Install the operand donor in a prepared bank whose source raw width may
    have been enlarged independently of its compact six width. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptCompactPassInput Require Seed.
From ManuscriptDeletionWalk Require Abstraction.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptCompactHit Require Children Prepared.
From ManuscriptReachOperand Require Guard Root.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Lemma move_bank G J f p next (mv:moves G J f)(b:Prepared.bank G p next):
 Prepared.bank J (act f p) (rn f next).
Proof.
 destruct b as [s fixed fees widths ready paid];constructor.
 - pose proof(mv _ s)as h;rewrite model_ren in h;exact h.
 - pose proof(mv _ fixed)as h;rewrite Abstraction.fixed_ren in h;exact h.
 - pose proof(mv _ fees)as h;rewrite Bank.fees_ren in h;exact h.
 - rewrite <-Six.widths_sub in widths;pose proof(mv _ widths)as h.
   rewrite ArithmeticFormulaActions.rename_subst_formula,Six.widths_sub in h;exact h.
 - pose proof(mv _ ready)as h;rewrite Bank.ready_ren in h;exact h.
 - intros i member;exact(mv _ (paid i member)).
Qed.

Theorem start G e a h v F L U N x y cf cu c V H W R D E q T g p next Z
 (models:derives G(HitTyping.models e))(site:HitTyping.site G e a h v F L U N x y cf cu c)
 (fund:derives G(subst_formula e(RoundBudget.funding Var)))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (processed:derives G(typed V H(a 0)D E q U T g))
 (bank:Prepared.bank G p next)(compact:p 0=Children.width(e 20))
 (use:forall J f,moves G J f->forall P K,let b:=Root.install(act f p)P K in
   Prepared.bank J b(rn f next)->derives J(Guard.at_wire b(rn f(a 0))(rn f U))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof fund as local;rewrite RoundBudget.fund_sub in local.
 eapply(Root.start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _
  models site fund raw six processed).
 - rewrite compact;eapply transitive;[exact(fst(Children.input_widths G e local))|].
   apply ArithmeticTermTowerBounds.height_monotone;lia.
 - eapply transitive;[exact(Seed.height G(e 20))|].
   eapply transitive;[|exact(and_left _ _ _(Prepared.fees _ _ _ bank))].
   rewrite compact;apply ArithmeticTermTowerBounds.height_monotone;lia.
 - intros J f mv P K g0;exact(use _ _ mv P K(Root.installed_bank _ _ _ _ _ (move_bank _ _ _ _ _ mv bank))g0).
Qed.
Print Assumptions start.

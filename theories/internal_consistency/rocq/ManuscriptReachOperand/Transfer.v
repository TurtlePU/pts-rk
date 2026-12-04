(** Guard transfer on the physical child registers of the deletion walk. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
From ManuscriptDeletionWalk Require Abstraction AbstractionView LambdaRule Binder ApplicationData Child.
From ManuscriptDeletionConversion Require Assemble.
From ManuscriptCompactHit Require Active.
From ManuscriptReachOperand Require Guard.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Lemma application fn p a w t:
 Guard.at_request p (coords elim_app a) w =
 Guard.at_request p (ApplicationData.child fn a) (ApplicationData.state fn a w t).
Proof. reflexivity. Qed.
Lemma conversion p a w C:
 Guard.at_request p (coords TypingProgram.conversion a) w =
 Guard.at_request p (Assemble.child a) (Assemble.args w C).
Proof. reflexivity. Qed.
Lemma priced p x w d h:
 Guard.at_request p x (Child.priced w d h) = Guard.at_request p x w.
Proof. reflexivity. Qed.

Theorem body G p a w t
 (packet:LambdaRule.packet G p a w)
 (physical:derives G(AbstractionView.shifts p a w t))
 (parent:derives G(Guard.at_request p (coords intro_lam a) w)):
 derives G(Guard.at_request p (Abstraction.body_row a) (Abstraction.state a w t)).
Proof.
 destruct packet as [[[[fixed input] rank] child] fit].
 pose(eq:=and_left _ _ _(and_right _ _ _(and_left _ _ _ input))).
 pose(old:=ArithmeticCallBounds.forget_successor _ (a 0) _ (Workspace.field _ _ _ _ _ 0 child)).
 pose(depth:=ArithmeticCallBounds.forget_successor _ (w 1) _ (left_equality _ _ _ _ eq old)).
 apply and_intro;[exact(and_left _ _ _ parent)|].
 apply and_intro;[exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ depth)|].
 eapply(Active.enter G p (p 31)(p 32)(p 12)(p 13)(w 1) Zero (w 5)(t 5)).
 - exact(and_left _ _ _(and_left _ _ _ parent)).
 - exact(and_right _ _ _(and_left _ _ _ parent)).
 - exact(model_at (raw_banks _ p fixed) 10 ltac:(simpl;tauto)).
 - apply zero.
 - exact depth.
 - exact(and_right _ _ _(and_right _ _ _ parent)).
 - exact(and_left _ _ _ physical).
Qed.

(** Choosing the raised operand key, its classifier and the two recursive
    credit registers preserves the shifted operand and its successor depth. *)
Lemma body_priced p a w t A q d h:
 Guard.at_request p (Abstraction.body_row a)
 (Child.priced (Abstraction.state a w (Binder.witness (LambdaRule.classified t A) q)) d h) =
 Guard.at_request p (Abstraction.body_row a) (Abstraction.state a w t).
Proof. reflexivity. Qed.
Print Assumptions body.

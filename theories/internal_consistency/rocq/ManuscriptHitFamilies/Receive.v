From ManuscriptHitFamilies Require Rows.
From ManuscriptPassJoins Require PassErasure.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation md W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Lemma package G X K n T Y t y (l:derives G(erases X K n T t))(r:derives G(erases X K n Y y))
 (h:derives G(PassErasure.path X K n X t y)): derives G(Rows.result X X K n T Y).
Proof.
 eapply(Sites.take G X K X n t y _ h);intros J f p m bp eqn;rewrite Rows.result_ren.
 pose proof(m _ l)as cl;pose proof(m _ r)as cr;rewrite erases_ren in cl,cr.
 exact(Rows.put _ _ _ _ _ _ _ _ _ _ (Workspace.field _ _ _ _ _ 2 cl)(Workspace.field _ _ _ _ _ 2 cr)bp cl cr eqn).
Qed.
Lemma copy G cap X K W R V H U P n T Y
 (orig:derives G(md W R))(old:derives G(six X K W R))(dst:derives G(md U P))(joint:derives G(six V H U P))
 (wu:derives G(Le W U))(xv:derives G(Le X V))(out:derives G(Rows.result cap X K n T Y)):
 derives G(Rows.result cap V H n T Y).
Proof.
 eapply Rows.take;[exact out|];intros J f m t y p lt ly lp ct cy eqn;rewrite Rows.result_ren.
 pose proof(m _ orig)as o;pose proof(m _ dst)as d;rewrite model_rename in o,d.
 pose proof(m _ old)as s;pose proof(m _ joint)as j;rewrite model_ren in s,j.
 apply(Rows.put _ _ _ _ _ _ _ t y p lt ly lp);
 eapply(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ o d(m _ wu)s j(m _ xv));assumption.
Qed.
Print Assumptions copy.

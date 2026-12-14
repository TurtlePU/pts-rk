(** Keep the entry evidence available after opening a selected child. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticPairSquaring.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptDeletionWalk Require Import Abstraction Binder LambdaRule.
From ManuscriptCompactBinder Require Branch.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachAbstraction Require Body.
From ManuscriptRetainedEntry Require View Parent.
From ManuscriptPassDeletedRules Require LambdaTyping.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptOperandWeakening Require Result.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma test_ren R p a w t f:rename_formula f(Request.test R p(body_row a)(Abstraction.state a w t))=
 Request.test R(act f p)(body_row(act f a))(Abstraction.state(act f a)(act f w)(act f t)).
Proof. rewrite Request.test_ren;apply Request.test_ext;intros;[reflexivity|apply Body.body_ren|apply state_ren]. Qed.
Theorem site G J f p a w t (m:TypingViews.moves G J f)(data:View.data G p a w t):
 View.data J(act f p)(act f a)(act f w)(act f t).
Proof.
 destruct data as [packet [sh wr ph ty sq req guard vis]].
 constructor;[exact(LambdaRule.move _ _ _ _ _ _ m packet)|constructor].
 - pose proof(m _ sh)as v;rewrite shapes_ren in v;exact v.
 - pose proof(m _ wr)as v;rewrite wires_ren in v;exact v.
 - pose proof(m _ ph)as v;rewrite Branch.physical_ren in v;exact v.
 - pose proof(m _ ty)as v;unfold View.type_shift,LookupBanks.rows in v;rewrite fact_rename in v;exact v.
 - exact(m _ sq).
 - rewrite <-View.literal in req|-*;pose proof(m _ req)as v;rewrite test_ren in v;exact v.
 - pose proof(m _ guard)as v;rewrite test_ren in v;exact v.
 - intros i hi neq;pose proof(m _ (vis i hi neq))as v;cbn [rename_formula]in v;rewrite state_ren in v;exact v.
Qed.
Lemma key_ren a t q f:rn f(Parent.key a t q)=Parent.key(act f a)(act f t)(rn f q).
Proof. unfold Parent.key,LambdaTyping.cert;rewrite LabelViews.code_ren;reflexivity. Qed.
Lemma result_ren p a w t q f:rename_formula f(Parent.result p a w t q)=
 Parent.result(act f p)(act f a)(act f w)(act f t)(rn f q).
Proof. unfold Parent.result;rewrite Result.pair_ren,key_ren;reflexivity. Qed.
Lemma child_ren p a w t q f:rename_formula f(Parent.child p a w t q)=
 Parent.child(act f p)(act f a)(act f w)(act f t)(rn f q).
Proof. unfold Parent.child,TypingProgram.extend;rewrite Result.pair_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Print Assumptions site.

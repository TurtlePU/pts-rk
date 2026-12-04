(** One signed equality in its own literal Code and Tree model. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptHitCommon Require Edge.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Record edge G W R V H n s t l r e:Type:=Edge{
 raw:derives G(model W R(Succ W)); six:derives G(TypingProgram.model V R(Succ W)H);
 rows:derives G(ManuscriptHitCommon.Edge.rows V H n s t l r e)}.
Lemma move G J f W R V H n s t l r e (m:ArithmeticSourceModelWitnesses.extends G J f)
 (old:edge G W R V H n s t l r e):edge J(rn f W)(rn f R)(rn f V)(rn f H)(rn f n)(rn f s)(rn f t)(rn f l)(rn f r)(rn f e).
Proof.
 destruct old as [rw model0 eq];constructor.
 - pose proof(m _ rw)as h;rewrite model_rename in h;exact h.
 - pose proof(m _ model0)as h;rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ eq)as h;unfold ManuscriptHitCommon.Edge.rows,ManuscriptHitCommon.Edge.code,ManuscriptHitCommon.Edge.tree in h;
   cbn[rename_formula]in h;rewrite !fact_rename in h;exact h.
Qed.

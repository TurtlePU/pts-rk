(** The operator and the argument keep the current cutoff, operand and
    shortened context. Only the two deletion credit registers change. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptProbeTelescope Require TypingInduction WeakRows.
From ManuscriptDeletionWalk Require Rules Abstraction Child ApplicationData.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRoot Require Coordinates.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition head:=Rules.coords elim_app.
Definition state fn a w t h:=Child.priced(ApplicationData.state fn a w t)(Succ(w 14))h.
Lemma child_ren fn a f i:rn f(ApplicationData.child fn a i)=ApplicationData.child fn(act f a)i.
Proof. unfold ApplicationData.child;rewrite WeakRows.reg_ren;destruct fn;
 unfold ApplicationData.fields;cbn [map];rewrite ?ApplicationData.classifier_ren;reflexivity. Qed.
Lemma state_ren fn a w t h f i:rn f(state fn a w t h i)=state fn(act f a)(act f w)(act f t)(rn f h)i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]];
 destruct fn;unfold state,Child.priced,ApplicationData.state;try reflexivity;apply ApplicationData.classifier_ren. Qed.
Lemma align G p x v y w (s:Reached.site G p x v)(ex:forall i,x i=y i)(ev:forall i,v i=w i):
 Reached.site G p y w.
Proof.
 destruct s as [amb env old typ live zero fit];constructor;try assumption.
 - unfold TypingInduction.judgment,TypingInduction.fields_of in typ|-*;repeat rewrite ex in typ;exact typ.
 - rewrite <-Coordinates.literal in live|-*.
   eapply(eq_rect _ (derives G)live _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[|intros;apply ex].
   intro i;unfold ArithmeticFusedSymbolicVectorClock.assignment;destruct(Nat.ltb i 16);[apply ev|reflexivity].
 - rewrite <-ev;exact zero.
 - intros;rewrite <-ev;apply fit;assumption.
Qed.
Lemma parent_move G J f p a w (m:moves G J f)(s:Reached.site G p(head a)w):
 Reached.site J(act f p)(head(act f a))(act f w).
Proof. eapply(align _ _ _ _ _ _ (Reached.move _ _ _ _ _ _ m s));[intros;apply Abstraction.head_ren;cbn;auto 8|reflexivity]. Qed.
Lemma move G J f p a w t h fn (m:moves G J f)
 (s:Reached.site G p(ApplicationData.child fn a)(state fn a w t h)):
 Reached.site J(act f p)(ApplicationData.child fn(act f a))(state fn(act f a)(act f w)(act f t)(rn f h)).
Proof. eapply(align _ _ _ _ _ _ (Reached.move _ _ _ _ _ _ m s));[apply child_ren|apply state_ren]. Qed.
Lemma details_ren p a w t f:rename_formula f(ApplicationData.details p a w t)=
 ApplicationData.details(act f p)(act f a)(act f w)(act f t).
Proof. apply ApplicationData.details_ren. Qed.
Definition kids G p a:=premises G(p 1)(Succ(p 0))(recursive_rows elim_app a).
Definition raw G p a:=premises G(p 2)(Succ(p 3))(original elim_app a).
Lemma kids_move G J f p a (m:moves G J f)(k:kids G p a):kids J(act f p)(act f a).
Proof. pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m k)as v;rewrite WeakRows.child_ren in v by(cbn;auto 8);exact v. Qed.
Lemma raw_move G J f p a (m:moves G J f)(r:raw G p a):raw J(act f p)(act f a).
Proof. pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m r)as v;rewrite WeakRows.raw_ren in v by(cbn;auto 8);exact v. Qed.
Print Assumptions move.

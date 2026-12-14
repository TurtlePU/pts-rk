(** Source-key restrictions for an internal traversal of the six physical rules.
    Slot 0 denotes the old certificate key. Subsequent slots are ambient. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptDeletionWalk Require Rules.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition good D (p:env) c:=ArithmeticFusedSymbolicVectorClock.value 1 D p(fun _=>c).
Lemma good_sub D p c f:subst_formula f(good D p c)=good D(mapped(subst_term f)p)(subst_term f c).
Proof. apply ArithmeticFusedSymbolicVectorClock.value_sub. Qed.
Lemma good_ren D p c f:rename_formula f(good D p c)=good D(mapped(rename_term f)p)(rename_term f c).
Proof. apply ArithmeticFusedSymbolicVectorClock.value_ren. Qed.
Record laws D:Type:=Laws {
 small:bounded D;
 child:forall G p a,derives G(good D p(Rules.coords intro_lam a 0))->derives G(good D p(a 8));
 application:forall G p a,derives G(good D p(Rules.coords elim_app a 0))->derives G Bot;
 conversion:forall G p a,derives G(good D p(Rules.coords TypingProgram.conversion a 0))->derives G Bot
}.

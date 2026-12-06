(** The raw table used by a six-rule typing at the fresh classifier can
    install the zero index, even when the last typing row is conversion. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericConstructors ArithmeticNumericRecovery
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions ArithmeticEquality.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews GradeInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Definition index W R := fact R (Succ W) Natural [nc 0;Zero].
Lemma index_ren W R f : rename_formula f (index W R)=index (rn f W) (rn f R).
Proof. unfold index;rewrite fact_rename;reflexivity. Qed.

Local Lemma from_number G W R x y (raw:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (number:derives G (fact R (Succ W) Natural [x;y])) : derives G (index W R).
Proof.
 apply ArithmeticNumericConstructors.zero;[exact raw|].
 eapply ArithmeticOrderDeductions.transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ number))].
 apply ArithmeticNumericRecovery.head_monotone;apply ArithmeticOrderDeductions.zero.
Qed.

Local Lemma from_variable G W V R H n u (raw:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (six:derives G (TypingProgram.model V R (Succ W) H))
 (row:derives G (erases V H n FreshTest.var0 u)) : derives G (index W R).
Proof.
 eapply (inspect_shape _ _ _ _ _ _ evar (fun _=>nc 0) _ _ six row).
 intros J f a move _ _ _ [_ original];rewrite index_ren.
 pose proof(move _ raw) as raw';rewrite model_rename in raw'.
 exact(from_number _ _ _ _ _ raw' (original 0 _ _ eq_refl)).
Qed.

Theorem from_typing G W V R H n D E c t g (raw:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (six:derives G (TypingProgram.model V R (Succ W) H))
 (typed:derives G (GradeInduction.typed V H n D E c t FreshTest.var0 g)) : derives G (index W R).
Proof.
 eapply (TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family six typed).
 intros k ok;destruct k;cbn in ok;try solve [exfalso;intuition discriminate].
 all:intros J f a move fields children original;rewrite index_ren;
     pose proof(move _ raw) as raw';rewrite model_rename in raw'.
 1-5:exact(from_number _ _ _ _ _ raw' (original 0 _ _ eq_refl)).
 pose proof(move _ six) as six';rewrite TypingViews.model_ren in six'.
 eapply(from_variable _ _ _ _ _ (a 0)(a 10) raw' six').
 exact(transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _) (fields 5) (children 2 _ _ eq_refl)).
Qed.

Print Assumptions from_typing.

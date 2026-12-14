(** Initial and forbidden entries of a finite observation table. Both the
    positive universe rows and the negative fresh row are limited to
    the same checker window and budget as the physical deduction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCallSyntax ArithmeticCallCongruence
 ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticDiscreteOrder ArithmeticOrderDeductions
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable.
From ManuscriptArithmeticTerminal Require FreshTest SortObservation Observability.
From ManuscriptArithmeticTyping Require ErasureFunction.
From ManuscriptArithmeticTransport Require Import TraceActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation marker:=FreshTest.sort_input.
Definition seeds V F:=All (Imp (Le (marker (Var 0)) (sh V)) (state (sh F) Zero (marker (Var 0)))).
Lemma seeds_ren V F f:rename_formula f(seeds V F)=seeds (rn f V)(rn f F).
Proof. unfold seeds;cbn [rename_formula];rewrite state_ren,!Observability.sort_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma marker_sub s i:subst_term s (marker i)=marker (subst_term s i).
Proof.
 unfold FreshTest.sort_input,SortObservation.tuple;cbn [SortObservation.apply_fields];repeat first
 [rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst];reflexivity.
Qed.
Lemma start G V F h (D:derives G(seeds V F)) (room:derives G(Le (marker h) V)):
 derives G(state F Zero (marker h)).
Proof.
 pose proof (all_elim _ _ h D) as A;unfold inst in A;cbn [subst_formula] in A;
 rewrite state_sub,!marker_sub,!instantiate_shift_term in A;exact (imp_elim _ _ _ A room).
Qed.
Lemma change_subject G F j x y (E:derives G(Eq x y)) (P:derives G(state F j x)):derives G(state F j y).
Proof. eapply ArithmeticCallCongruence.member_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact E]|exact P]. Qed.
Lemma sort_state G V R m H F n i z (model:derives G(TypingProgram.model V R m H))
 (S:derives G(seeds V F)) (E:derives G(fact H (Succ V) Code [n;TypingProgram.sort i;z])):
 derives G(state F Zero z).
Proof.
 eapply (ErasureFunction.sort_marker _ _ _ _ _ _ _ _ _ model E).
 intros J f k h mv rank high same;rewrite state_ren.
 pose proof (mv _ S) as seed;rewrite seeds_ren in seed.
 pose proof (mv _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 E))) as room.
 eapply change_subject;[apply symmetry;exact same|].
 eapply start;[exact seed|eapply ArithmeticOrderDeductions.left_equality;[exact same|exact room]].
Qed.

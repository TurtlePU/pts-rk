(** Store an exact copied label in the chosen lexical observers, with
    bounds measured on raw syntax and copied labels separately. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedStampConstructors ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.
Module ArithmeticStampCopyLexicalRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax.
Local Abbreviation fs:=(nat->term).
Local Ltac summand:=first [apply reflexive|match goal with |-derives _ (Le _ (Add ?l ?r))=>first [eapply transitive with (t:=l);[summand|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive with (t:=r);[summand|apply ArithmeticDigitBounds.extend_left]] end].
Definition old G p:derives G (Le (p 0) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition raw G p:derives G (Le (p 4) (scalar p)). Proof. unfold scalar,width;summand. Defined.
Definition copy G p:derives G (Le (p 20) (scalar p)). Proof. unfold scalar,width;summand. Defined.
Definition depth G p j x (O:derives G (shifted p j x)):derives G (Le (Add (p 19) j) (scalar p)).
Proof. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticAdditionOrder.right_monotone;exact (offset_bound G p j x O 1). Defined.
Definition raw_field G p k x t u (O:derives G (replaced p k x t u)) z:derives G (Le (nth z [k;x;t;u] Zero) (scalar p)).
Proof. eapply transitive;[exact (raw_bound _ _ _ _ _ _ O z)|apply raw]. Defined.
Definition copy_field G p k t l a (C:derives G (copied p k t l a)) z:derives G (Le (nth z [p 18;k;t;l;a] Zero) (scalar p)).
Proof. eapply transitive;[exact (copy_bound _ _ _ _ _ _ C z)|apply copy]. Defined.
Definition numeral G p c n (N:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) Natural [c;n])) z:derives G (Le (nth z [c;n] Zero) (scalar p)).
Proof. eapply transitive;[|apply raw];apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Natural [c;n] z N). Defined.
Definition params (p:fs) z:=match z with 0=>p 9|1=>p 10|2=>p 5|_=>Succ(p 4) end.
Definition select G p q (s:fs) (T:tables G p) (L:forall z,z<ArithmeticSelectedStampCases.arity q->derives G (Le (s z) (scalar p)))
 (N:derives G (Le (s 0) (scalar p))) (I:derives G (Le (s 1) (scalar p))) (W:derives G (Le (s 2) (scalar p)))
 (U:derives G (Le (ArithmeticSelectedStampProgram.source q s) (scalar p))) (B:derives G (Le (ArithmeticSelectedStampProgram.stamp q s) (scalar p)))
 (C:derives G (ArithmeticSelectedStampCases.constraints q s)) (F:ArithmeticSelectedStampCases.data G q (params p) s):
 derives G (ArithmeticSelectedStampCases.entry (params p) (s 0) (s 1) (ArithmeticSelectedStampProgram.source q s) (ArithmeticSelectedStampProgram.stamp q s) (s 2)).
Proof.
 pose (w:=scalar p);assert (cap:derives G (Le (ArithmeticSelectedStampProgram.query w w w w w) (p 9))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (sized _ _ T)]).
 eapply ArithmeticSelectedStampConstructors.install;[exact (ArithmeticStampCopyLexicalStorage.select T)| | |exact C|exact F].
 - intros z e;eapply transitive;[exact (L z e)|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat w 5) 0)|exact cap].
 - eapply transitive;[|exact cap];unfold ArithmeticSelectedStampConstructors.head_code,ArithmeticSelectedStampProgram.query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|assumption].
Defined.
Definition guard G p q (s:fs) (T:tables G p) (L:forall z,z<ArithmeticGuardedStampConstructors.arity q->derives G (Le (s z) (scalar p)))
 (N:derives G (Le (s 0) (scalar p))) (U:derives G (Le (ArithmeticGuardedStampProgram.source q s) (scalar p)))
 (B:derives G (Le (ArithmeticGuardedStampProgram.stamp q s) (scalar p)))
 (D:ArithmeticGuardedStampConstructors.data G (p 9) (p 16) q s) (C:ArithmeticGuardedStampConstructors.bound_body G (p 9) (p 10) q s):
 derives G (ArithmeticGuardedStampProgram.guarded (p 16) (p 9) (s 0) (ArithmeticGuardedStampProgram.source q s) (ArithmeticGuardedStampProgram.stamp q s)).
Proof.
 pose (w:=scalar p);assert (cap:derives G (Le (ArithmeticGuardedStampProgram.query w w w) (p 9))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (sized _ _ T)]).
 eapply ArithmeticGuardedStampConstructors.install;[exact (ArithmeticStampCopyLexicalStorage.guard T)| | |exact D|exact C].
 - intros z e;eapply transitive;[exact (L z e)|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat w 3) 0)|exact cap].
 - eapply transitive;[|exact cap];unfold ArithmeticGuardedStampConstructors.head_code,ArithmeticGuardedStampProgram.query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|assumption].
Defined.
End ArithmeticStampCopyLexicalRows.
Print Assumptions ArithmeticStampCopyLexicalRows.select.

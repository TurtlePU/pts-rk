(** The storage for freshness tests depends on the source rank table, the
    one offset observer, and the requested grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedStampConstructors ArithmeticSelectedGapSyntax.
Module ArithmeticSelectedGapStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedGapSyntax.ArithmeticSelectedGapSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation qs:=ArithmeticSelectedStampProgram.query.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition scalar (p:fs):=Add (Add (p 0) (p 4)) (Add (width p) (p 8)).
Definition cost p:=let w:=scalar p in qs w w w w w.
Definition params (p:fs) i:=match i with 0=>p 9|1=>p 10|2=>p 5|_=>Succ(p 4) end.
Record tables G p:=Tables { shifted:derives G (ArithmeticOffsetShiftProgram.model (p 4) (p 5) (Succ(p 4)) (p 6) (Succ(p 4)));
 graph:derives G (ArithmeticSelectedStampCases.model_at (params p));room:derives G (Le (cost p) (p 9)) }.
Arguments shifted {G p} _.
Arguments graph {G p} _.
Arguments room {G p} _.
Definition lift G p K f (v:ext G K f) (T:tables G p):tables K (ren f p).
Proof. constructor;[pose proof (v _ (shifted T)) as a;rewrite ArithmeticOffsetShiftProgram.model_rename in a;exact a|pose proof (v _ (graph T)) as a;unfold ArithmeticSelectedStampCases.model_at in a;rewrite ArithmeticSelectedStampProgram.model_rename in a;exact a|exact (v _ (room T))]. Defined.
Local Ltac summand:=first [apply reflexive|match goal with |-derives _ (Le _ (Add ?l ?r))=>first [eapply transitive with (t:=l);[summand|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive with (t:=r);[summand|apply ArithmeticDigitBounds.extend_left]] end].
Definition old G p:derives G (Le (p 0) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition oper G p:derives G (Le (p 4) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition wanted G p:derives G (Le (p 8) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition input_bound G p k i t u (H:derives G (input p k i t u)) j:derives G (Le (nth j [k;p 7;t;u] Zero) (scalar p)).
Proof. eapply transitive;[exact (field _ _ _ _ _ _ H j)|apply oper]. Defined.
Definition query_index G p k i t u (H:derives G (input p k i t u)):derives G (Le i (scalar p)).
Proof. eapply transitive;[exact (index_bound _ _ _ _ _ _ H)|unfold scalar;summand]. Defined.
Definition depth G p k i n t u (N:derives G (Le n (p 0))) (H:derives G (input p k i t u)):derives G (Le (Add n (p 7)) (scalar p)).
Proof. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticAdditionOrder.monotone;[exact N|exact (field _ _ _ _ _ _ H 1)]. Defined.
Definition numeral G p c i (N:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) Natural [c;i])) j:derives G (Le (nth j [c;i] Zero) (scalar p)).
Proof. eapply transitive;[|apply oper];apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Natural [c;i] j N). Defined.
Theorem install G p q (s:fs) (T:tables G p) (L:forall i,i<ArithmeticSelectedStampCases.arity q->derives G (Le (s i) (scalar p)))
 (N:derives G (Le (s 0) (scalar p))) (I:derives G (Le (s 1) (scalar p))) (W:derives G (Le (s 2) (scalar p)))
 (U:derives G (Le (ArithmeticSelectedStampProgram.source q s) (scalar p))) (B:derives G (Le (ArithmeticSelectedStampProgram.stamp q s) (scalar p)))
 (C:derives G (ArithmeticSelectedStampCases.constraints q s)) (F:ArithmeticSelectedStampCases.data G q (params p) s):
 derives G (ArithmeticSelectedStampCases.entry (params p) (s 0) (s 1) (ArithmeticSelectedStampProgram.source q s) (ArithmeticSelectedStampProgram.stamp q s) (s 2)).
Proof.
 eapply ArithmeticSelectedStampConstructors.install;[exact (graph T)| | |exact C|exact F].
 - intros i e;eapply transitive;[exact (L i e)|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat (scalar p) 5) 0)|exact (room T)].
 - eapply transitive;[|exact (room T)];unfold ArithmeticSelectedStampConstructors.head_code,cost,qs,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|assumption].
Defined.
End ArithmeticSelectedGapStorage.
Print Assumptions ArithmeticSelectedGapStorage.install.

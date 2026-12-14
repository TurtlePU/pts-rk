(** Store occurrence selection and the recursive binder checks above the
    existing grade carrier. The two new query arities have fixed size. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticRankStampNodes ArithmeticRankStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampProgram ArithmeticSelectedStampConstructors ArithmeticSelectedStampCases ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors.
Module ArithmeticSelectedStampStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankStampWitness.ArithmeticRankStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation selectq:=ArithmeticSelectedStampProgram.query.
Local Abbreviation guardq:=ArithmeticGuardedStampProgram.query.
Definition size P:=let c:=carrier P in Add (selectq c c c c c) (guardq c c c).
Definition small G P x (H:derives G (Le x (carrier P))):derives G (Le x (size P)).
Proof. pose (c:=carrier P);eapply transitive;[exact H|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [c;c;c;c;c] 0)|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition params P V (i:nat):=match i with 0=>size P|1=>V|2=>syntax_table P|_=>Succ (syntax_bound P) end.
Definition sel P V n k t l a:=ArithmeticSelectedStampProgram.selected V (size P) n k t l a.
Definition guard P H n t l:=ArithmeticGuardedStampProgram.guarded H (size P) n t l.
Definition graphs P V H:=And (ArithmeticSelectedStampProgram.model (size P) (syntax_table P) (Succ (syntax_bound P)) V)
 (ArithmeticGuardedStampProgram.model (size P) V (Succ (size P)) H).
Lemma graphs_ren P V H f:rename_formula f (graphs P V H)=graphs (rename_parameters f P) (rename_term f V) (rename_term f H).
Proof. unfold graphs;cbn [rename_formula];rewrite ArithmeticSelectedStampProgram.model_rename,ArithmeticGuardedStampProgram.model_rename;reflexivity. Qed.
Definition select_head G P n k t l a (N:derives G (Le n (carrier P))) (K:derives G (Le k (carrier P))) (T:derives G (Le t (carrier P)))
 (L:derives G (Le l (carrier P))) (A:derives G (Le a (carrier P))):derives G (Le (selectq n k t l a) (size P)).
Proof. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition guard_head G P n t l (N:derives G (Le n (carrier P))) (T:derives G (Le t (carrier P))) (L:derives G (Le l (carrier P))):derives G (Le (guardq n t l) (size P)).
Proof. eapply transitive;[|apply ArithmeticDigitBounds.extend_left];repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition select G q P V H (s:fs) g h (M:derives G (graphs P V H))
 (E:derives G (entry P (s 9) (s 0) (ArithmeticSelectedStampProgram.source q s) (ArithmeticSelectedStampProgram.stamp q s) g h))
 (F:forall i,i<ArithmeticSelectedStampCases.arity q->derives G (Le (s i) (carrier P)))
 (K:derives G (Le (s 1) (width P))) (A:derives G (Le (s 2) (width P)))
 (T:derives G (ArithmeticSelectedStampCases.constraints q s)) (D:ArithmeticSelectedStampCases.data G q (params P V) s):
 derives G (sel P V (s 0) (s 1) (ArithmeticSelectedStampProgram.source q s) (ArithmeticSelectedStampProgram.stamp q s) (s 2)).
Proof. eapply (ArithmeticSelectedStampConstructors.install _ q (params P V) s);[eapply and_left;exact M|intros i I;apply small,F,I| |exact T|exact D].
 apply select_head;first [exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 1 E)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 2 E)|
 exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 E)|apply ArithmeticRankStampNodes.capacity;assumption]. Defined.
Definition guard_node G q P V H (s:fs) g h (M:derives G (graphs P V H))
 (E:derives G (entry P (s 9) (s 0) (ArithmeticGuardedStampProgram.source q s) (ArithmeticGuardedStampProgram.stamp q s) g h))
 (F:forall i,i<ArithmeticGuardedStampConstructors.arity q->derives G (Le (s i) (carrier P)))
 (D:ArithmeticGuardedStampConstructors.data G (size P) H q s) (B:ArithmeticGuardedStampConstructors.bound_body G (size P) V q s):
 derives G (guard P H (s 0) (ArithmeticGuardedStampProgram.source q s) (ArithmeticGuardedStampProgram.stamp q s)).
Proof. eapply (ArithmeticGuardedStampConstructors.install _ _ _ _ q s);[eapply and_right;exact M|intros i I;apply small,F,I| |exact D|exact B].
 apply guard_head;first [exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 1 E)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 2 E)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 E)]. Defined.
End ArithmeticSelectedStampStorage.
Print Assumptions ArithmeticSelectedStampStorage.select.
Print Assumptions ArithmeticSelectedStampStorage.guard_node.

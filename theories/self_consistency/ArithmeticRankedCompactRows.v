(** Rebuild one graded occurrence in a designated small observer. The old
    table and its unused local values have no effect on the new carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampConstructors ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRankedCompactRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Definition cap B:=query B B B B B B.
Definition trim k (s:fs) (i:nat):=match k,i with Application _,9=>Zero|_,_=>s i end.
Definition left_small G x y:derives G (Le x (ArithmeticTreeCodes.pair_term x y)).
Proof. apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound. Defined.
Definition right_small G x y:derives G (Le y (ArithmeticTreeCodes.pair_term x y)).
Proof. apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. Defined.
Definition grade_bound G k s:derives G (Le (grade k s) (stamp k s)).
Proof. destruct k as [[]|[]|[]];try apply reflexive;try apply zero;try apply left_small;eapply transitive;apply left_small. Defined.
Definition stamp_parts G k (s:fs) (node:match k with Leaf _=>False|_=>True end):
 derives G (And (Le (s 4) (stamp k s)) (Le (s 5) (stamp k s))).
Proof. destruct k as [[]|[]|[]];try contradiction. all:apply and_intro;[eapply transitive;[apply left_small|apply right_small]|eapply transitive;apply right_small]. Defined.
Definition field G p d n t l g h i (H:derives G (entry p d n t l g h)):derives G (Le (nth i [d;n;t;l;g;h] Zero) (p 0)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [d;n;t;l;g;h] i H). Defined.
Local Ltac childs L R:=first [exact (L 2)|exact (L 3)|exact (L 4)|exact (L 5)|exact (R 2)|exact (R 3)|exact (R 4)|exact (R 5)].
Local Ltac domain L B:=eapply transitive;[apply right_small|eapply transitive;[apply left_small|exact L]].
Definition locals G p k (s:fs) B (W:derives G (Le B (p 0))) (D:derives G (Le (s 0) B))
 (N:derives G (Le (s 1) B)) (S0:derives G (Le (source k s) B)) (L:derives G (Le (stamp k s) B))
 (data0:data G k p s):forall i,i<arity k->derives G (Le (trim k s i) (p 0)).
Proof.
 pose proof (transitive _ _ _ _ (grade_bound G k s) L) as G0.
 assert (next:forall x,derives G (Le x B)->derives G (Le x (p 0))) by (intros x b;eapply transitive;eassumption).
 destruct k as [bit|bit|bit].
 - destruct bit;intros [|[|[|[|i]]]] z;cbn [trim];try (cbn in z;lia);apply next;first [exact D|exact N|exact L|eapply transitive;[apply right_small|exact S0]].
 - destruct data0 as [LL RR];pose proof (field _ _ _ _ _ _ _ _ 0 LL) as dummy;pose (ll:=fun i=>field _ _ _ _ _ _ _ _ i LL);pose (rr:=fun i=>field _ _ _ _ _ _ _ _ i RR).
   destruct bit;intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] z;cbn [trim];try (cbn in z;lia);first [childs ll rr|apply next;first [exact D|exact N|exact G0|domain L B]].
 - destruct data0 as [LL RR];pose (ll:=fun i=>field _ _ _ _ _ _ _ _ i LL);pose (rr:=fun i=>field _ _ _ _ _ _ _ _ i RR).
   destruct bit;intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] z;cbn [trim];try (cbn in z;lia);first [childs ll rr|apply zero|apply next;first [exact D|exact N|exact G0]].
Defined.
Definition install G p k s B (M:derives G (model_at p)) (W:derives G (Le (cap B) (p 0)))
 (O:derives G (Le one B)) (D:derives G (Le (s 0) B)) (N:derives G (Le (s 1) B))
 (T:derives G (Le (source k s) B)) (L:derives G (Le (stamp k s) B))
 (C:derives G (constraints k s)) (F:data G k p s):derives G (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)).
Proof.
 assert (B0:derives G (Le B (p 0))) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat B 6) 0)|exact W]).
 assert (g:derives G (Le (grade k s) B)) by (eapply transitive;[apply grade_bound|exact L]).
 assert (h:derives G (Le (flag k) B)) by (destruct k as [[]|[]|[]];first [exact O|apply zero]).
 assert (head:derives G (Le (ArithmeticRankStampConstructors.head_code k s) (p 0))).
 { eapply transitive;[|exact W];unfold cap,ArithmeticRankStampConstructors.head_code,query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|assumption]. }
 pose proof (locals G p k s B B0 D N T L F) as small.
 destruct k as [[]|[]|[]];match goal with |-derives _ (entry _ _ _ (source ?q _) _ _ _)=>eapply (ArithmeticRankStampConstructors.install _ q p (trim q s)) end;first [exact M|exact small|exact head|exact C|exact F].
Defined.
End ArithmeticRankedCompactRows.
Print Assumptions ArithmeticRankedCompactRows.install.

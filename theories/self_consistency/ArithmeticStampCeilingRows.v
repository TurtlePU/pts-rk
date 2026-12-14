(** Rebuild a hereditary grade bound using only the concrete output term,
    its stamp and their immediate children. Unused clause fields are zero. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews.
Module ArithmeticStampCeilingRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation actual:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation model:=ArithmeticRankedLabelCeiling.model.
Local Abbreviation query:=ArithmeticRankedLabelCeiling.query.
Local Abbreviation domain:=ArithmeticRankedLabelCeiling.domain.
Definition fields k (s:fs) B (i:nat):=match i with 0=>B|2=>s 2|3=>match k with Leaf v=>stamp_leaf v (s 3)|_=>s 3 end
 |4|5=>s i|10=>match k with Leaf _=>Zero|_=>s 10 end|11=>grade k s|_=>Zero end.
Definition bound G V Z B t l i (E:derives G (actual Z V B t l)):derives G (Le (nth i [B;t;l] Zero) V).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ V) Context [B;t;l] i E). Defined.
Definition size B:=query B B B.
Definition pay G W V B t l (M:derives G (Le (size W) V)) (BB:derives G (Le B W)) (TT:derives G (Le t W)) (LL:derives G (Le l W)):derives G (Le (query B t l) V).
Proof. eapply transitive;[|exact M];repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Theorem install G V Z B k (s:fs) (M:derives G (model V Z)) (P:derives G (Le (query B (source k s) (stamp k s)) V))
 (GB:derives G (Le (grade k s) B)) (DB:derives G (Le (domain k s) B)) (C:derives G (ArithmeticRankedLabelViews.children Z V B k s)):
 derives G (actual Z V B (source k s) (stamp k s)).
Proof.
 pose (f:=fields k s B);assert (fee:forall i,derives G (Le (nth i [B;source k s;stamp k s] Zero) V)) by (intro i;eapply transitive;[exact (ArithmeticCallBounds.call_field G Context _ i)|exact P]).
 pose proof (fee 0) as bv;pose proof (transitive _ _ _ _ GB bv) as gv;pose proof (transitive _ _ _ _ DB bv) as dv.
 assert (L:forall i,i<ArithmeticRankedLabelCeiling.arity k->derives G (Le (f i) V)).
 { destruct k as [bit|bit|bit];unfold f.
   - destruct bit;intros [|[|[|[|j]]]] h;cbn [fields];first [exact bv|exact gv|apply zero|eapply transitive;[apply ArithmeticRankedCompactRows.right_small|exact (fee 1)]|cbn in h;lia].
   - pose (a:=fun i=>bound G V Z B (s 2) (s 4) i (and_left _ _ _ C));pose (b:=fun i=>bound G V Z B (s 3) (s 5) i (and_right _ _ _ C)).
     destruct bit;intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] h;cbn [fields];first [exact bv|exact gv|exact dv|exact (a 1)|exact (a 2)|exact (b 1)|exact (b 2)|apply zero|cbn in h;lia].
   - pose (a:=fun i=>bound G V Z B (s 2) (s 4) i (and_left _ _ _ C));pose (b:=fun i=>bound G V Z B (s 3) (s 5) i (and_right _ _ _ C)).
     destruct bit;intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] h;cbn [fields];first [exact bv|exact gv|exact (a 1)|exact (a 2)|exact (b 1)|exact (b 2)|apply zero|cbn in h;lia]. }
 assert (checks:derives G (ArithmeticRankedLabelCeiling.constraints k f)) by (destruct k as [[]|[]|[]];(apply and_intro;[exact GB|apply and_intro;[exact DB|apply eq_reflexivity]])). 
 assert (children:ArithmeticRankedLabelCeiling.data G V Z k f) by (destruct k as [[]|[]|[]];first [exact tt|split;[eapply and_left;exact C|eapply and_right;exact C]]).
 destruct k as [[]|[]|[]];match goal with |-derives _ (actual _ _ _ (source ?r _) _)=>eapply (ArithmeticRankedLabelCeiling.install G V Z r f) end;first [exact M|exact L|exact P|exact checks|exact children].
Qed.
End ArithmeticStampCeilingRows.
Print Assumptions ArithmeticStampCeilingRows.install.

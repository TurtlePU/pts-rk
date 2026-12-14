(** Read the classifier of the sole fresh variable from the original
    lookup and shift clauses, at an arbitrary finite checker width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLookupViews ArithmeticOperationLeaves
 ArithmeticNormalLookupValues ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticLogicalDeductions ArithmeticEquality.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma fresh G W R i T (M:derives G(model W R (Succ W))) (L:derives G(fact R (Succ W) Lookup [probe_types;i;T])) :
 derives G(Eq T (sort (nc 0))).
Proof.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view _ _ _ _ _ _ _ M L)| |].
 - eapply ArithmeticOperationLeaves.shift_sort_value;[apply under;exact M|eapply and_right;apply here].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|apply here].
   pose proof (ArithmeticBoundedQuantifierBlocks.push 2 W _ _ (under _ (ArithmeticLookupViews.successor_view W R empty i T) _ M)) as src;
     unfold ArithmeticQuantifierBlocks.raise in src;rewrite ArithmeticCheckerFacts.model_rename in src.
   apply false_elim. eapply ArithmeticNormalLookupValues.empty_lookup;[apply under;exact src|].
   eapply and_left;eapply and_right;apply here.
Qed.
Print Assumptions fresh.

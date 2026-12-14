(** Two witnessed lifted rows with the same source and old stamp agree
    at a node as soon as all smaller source occurrences satisfy functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassComparisonSyntax ArithmeticLiftedPassComparisonChildren ArithmeticLiftedPassAgreementEffects.
Module ArithmeticLiftedPassAgreementNodes.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases.ArithmeticLiftedPassCases ArithmeticLiftedPassComparisonSyntax.ArithmeticLiftedPassComparisonSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation obs:=ArithmeticLiftedPassAgreementEffects.observers.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation tbind:=ArithmeticWorkerBodyParallelProgram.binder_tag.
Local Abbreviation rigid_shape:=ArithmeticWorkerBodyParallelProgram.rigid_shape.
Local Ltac distinct E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Definition binder G p t bit (s r:fs) (I:derives G (prior p t))(S:derives G (Eq (source (Binder bit) s)t))(N:derives G (Eq (s 0)(r 0)))
 (T:derives G (Eq (source (Binder bit) s)(source (Binder bit) r)))(E:derives G (Eq (old (Binder bit) s)(old (Binder bit) r)))
 (L:derives G (observations p (Binder bit) s))(R:derives G (observations (other p) (Binder bit) r)):
 derives G (equal (dest (Binder bit) s)(label (Binder bit) s)(dest (Binder bit) r)(label (Binder bit) r)).
Proof.
 pose proof (ArithmeticLiftedPassComparisonChildren.both G p t s r (tbind bit) true (pair (s 5)(s 6))(pair (r 5)(r 6)) (s 7)(s 9)(r 7)(r 9) I S N T E (and_left _ _ _ L)(and_left _ _ _ R)(and_right _ _ _ L)(and_right _ _ _ R)) as V.
 pose proof (and_left _ _ _ V) as f;pose proof (and_right _ _ _ V) as a.
 apply and_intro;[apply binary_equal;eapply and_left;first [exact f|exact a]|apply ArithmeticCallCongruence.pair_equal;[eapply ArithmeticPairDeductions.first;exact E|apply ArithmeticCallCongruence.pair_equal;eapply and_right;first [exact f|exact a]]].
Defined.
Definition app (k:option rigid_shape):=match k with Some h=>Keep h|None=>Beta end.
Definition appchildren G p k s (O:derives G (observations p (app k) s)):derives G (And (first p (app k) s)(second p (app k) s)).
Proof. destruct k;[exact O|apply and_intro;[eapply and_left;exact O|eapply and_left;eapply and_right;exact O]]. Defined.
Definition application G p t i j (s r:fs) (M:derives G (obs p))(I:derives G (prior p t))(S:derives G (Eq (binary TApp (s 1)(s 2))t))(N:derives G (Eq (s 0)(r 0)))
 (T:derives G (Eq (binary TApp (s 1)(s 2))(binary TApp (r 1)(r 2))))(E:derives G (Eq (old (Keep ArithmeticWorkerBodyParallelProgram.SortHead) s)(old (Keep ArithmeticWorkerBodyParallelProgram.SortHead) r)))
 (L:derives G (observations p (app i) s))(R:derives G (observations (other p) (app j) r)):
 derives G (equal (dest (app i) s)(label (app i) s)(dest (app j) r)(label (app j) r)).
Proof.
 pose proof (appchildren _ _ _ _ L) as l;pose proof (appchildren _ _ _ _ R) as r0.
 assert (V:derives G (And (equal (function (app i) s)(function_label (app i) s)(function (app j) r)(function_label (app j) r))(equal (s 8)(s 10)(r 8)(r 10)))).
 { eapply (ArithmeticLiftedPassComparisonChildren.both G p t s r TApp false (s 5)(r 5));[exact I|exact S|exact N|exact T|exact E|eapply and_left;exact l|eapply and_left;exact r0|destruct i;eapply and_right;exact l|destruct j;eapply and_right;exact r0]. }
 pose proof (and_left _ _ _ V) as f;pose proof (and_right _ _ _ V) as a;pose proof (and_left _ _ _ f) as F;pose proof (and_right _ _ _ f) as C;destruct i as [h|],j as [v|].
 - apply and_intro;[apply binary_equal;[exact F|eapply and_left;exact a]|apply ArithmeticCallCongruence.pair_equal;[eapply ArithmeticPairDeductions.first;exact E|apply ArithmeticCallCongruence.pair_equal;[exact C|eapply and_right;exact a]]].
 - destruct h;distinct F.
 - destruct v;distinct F.
 - eapply ArithmeticLiftedPassAgreementEffects.beta;[exact M|do 2 eapply and_right;exact L|do 2 eapply and_right;exact R|eapply and_left;exact a|eapply and_right;exact a|eapply binary_second;exact F|do 2 eapply ArithmeticPairDeductions.second;exact C].
Defined.
Theorem compare G p t i j (s r:fs) (M:derives G (obs p))(I:derives G (prior p t))(S:derives G (Eq (source i s)t))(N:derives G (Eq (s 0)(r 0)))
 (T:derives G (Eq (source i s)(source j r)))(E:derives G (Eq (old i s)(old j r)))(L:derives G (observations p i s))(R:derives G (observations (other p) j r)):
 derives G (equal (dest i s)(label i s)(dest j r)(label j r)).
Proof.
 destruct i as [x|x|x|],j as [y|y|y|].
 - apply and_intro;[exact T|exact E].
 - destruct x,y;distinct T.
 - destruct x;distinct T.
 - destruct x;distinct T.
 - destruct x,y;distinct T.
 - destruct x,y;first [distinct T|eapply binder;[exact I|exact S|exact N|exact T|exact E|exact L|exact R]].
 - destruct x;distinct T.
 - destruct x;distinct T.
 - destruct y;distinct T.
 - destruct y;distinct T.
 - exact (application G p t (Some x)(Some y) s r M I S N T E L R).
 - exact (application G p t (Some x) None s r M I S N T E L R).
 - destruct y;distinct T.
 - destruct y;distinct T.
 - exact (application G p t None (Some y) s r M I S N T E L R).
 - exact (application G p t None None s r M I S N T E L R).
Qed.
End ArithmeticLiftedPassAgreementNodes.
Print Assumptions ArithmeticLiftedPassAgreementNodes.compare.

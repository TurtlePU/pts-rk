(** Compare two assignments for one erasure clause. Products use the two
    recursive erasures, the two encoded levels and both physical Shift rows. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticEquality ArithmeticCallCongruence
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticTreeDeductions
 ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity ArithmeticShiftFunctionality.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews ErasureFunctionRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation left_field := ArithmeticBinaryConstructors.binary_first.
Local Abbreviation right_field := ArithmeticBinaryConstructors.binary_second.
Local Abbreviation sort_field := ArithmeticTreeDeductions.unary_injective.
Local Abbreviation left_lt := ArithmeticBinaryConstructors.first_bound.
Local Abbreviation right_lt := ArithmeticBinaryConstructors.second_bound.
Local Abbreviation bin_eq := ArithmeticBinaryConstructors.binary_equal.
Lemma sort_equal G a b (E:derives G(Eq a b)) : derives G(Eq (sort a) (sort b)).
Proof. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact E]. Qed.
Lemma tuple_equal G x y z A B x' y' z' A' B'
 (X:derives G(Eq x x')) (Y:derives G(Eq y y')) (Z:derives G(Eq z z'))
 (D:derives G(Eq A A')) (C:derives G(Eq B B')) :
 derives G(Eq (TypingProgram.tuple x y z A B) (TypingProgram.tuple x' y' z' A' B')).
Proof. unfold TypingProgram.tuple;repeat first [assumption|apply eq_reflexivity|apply bin_eq]. Qed.
Lemma high_equal G W R l l' i i' h h' (M:derives G(model W R (Succ W)))
 (E:derives G(Eq l l')) (L:derives G(fact R (Succ W) Natural [l;i]))
 (L':derives G(fact R (Succ W) Natural [l';i']))
 (U:derives G(fact R (Succ W) Natural [h;plus3 i]))
 (U':derives G(fact R (Succ W) Natural [h';plus3 i'])) : derives G(Eq h h').
Proof.
 assert (rank:derives G(Eq i' i)).
 { eapply ArithmeticNaturalFunctionality.natural_unique;[exact M|exact L'|].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [l;i]);[|exact L].
   split;[exact E|split;[apply eq_reflexivity|exact tt]]. }
 eapply ArithmeticNaturalInjectivity.natural_injective;[exact M|exact U|].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [h';plus3 i']);[|exact U'].
 split;[apply eq_reflexivity|split;[do 3 apply successor;exact rank|exact tt]].
Qed.
Lemma shifted_equal G W R t t' x x' (M:derives G(model W R (Succ W)))
 (E:derives G(Eq t t')) (S:derives G(fact R (Succ W) Shift [Zero;t;x]))
 (S':derives G(fact R (Succ W) Shift [Zero;t';x'])) : derives G(Eq x x').
Proof.
 eapply ArithmeticShiftFunctionality.shift_unique;[exact M|exact S|].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Zero;t';x']);[|exact S'].
 split;[apply eq_reflexivity|split;[apply symmetry;exact E|split;[apply eq_reflexivity|exact tt]]].
Qed.
Lemma compare G W V R H s a b parent (M:derives G(model W R (Succ W)))
 (I:derives G(prior V H parent)) (at_parent:derives G(Eq (full s a) parent))
 (same:derives G(Eq (full s a) (full s b)))
 (A:sites G V R (Succ W) H s a) (B:sites G V R (Succ W) H s b) :
 derives G(Eq (raw s a) (raw s b)).
Proof.
 destruct A as [C O], B as [D P].
 assert (rec:forall c d n m x y, derives G(Le (Succ c) (full s a)) -> derives G(Eq c d) ->
   derives G(erases V H n c x) -> derives G(erases V H m d y) -> derives G(Eq x y)).
 { intros c d n m x y lt E X Y;eapply child;[exact I| |exact E|exact X|exact Y].
   exact (ArithmeticOrderDeductions.right_equality _ _ _ _ at_parent lt). }
 destruct s.
 - apply tuple_equal;try apply eq_reflexivity;apply sort_equal.
   eapply high_equal;[exact M|exact (sort_field _ _ _ _ same)|
     exact (O 0 _ _ eq_refl)|exact (P 0 _ _ eq_refl)|exact (O 1 _ _ eq_refl)|exact (P 1 _ _ eq_refl)].
 - exact same.
 - pose proof (left_field _ _ _ _ _ _ same) as spine.
   pose proof (left_field _ _ _ _ _ _ spine) as ranks.
   apply tuple_equal;try apply eq_reflexivity.
   + apply sort_equal;eapply high_equal;[exact M|exact (sort_field _ _ _ _ (left_field _ _ _ _ _ _ ranks))|
       exact (O 0 _ _ eq_refl)|exact (P 0 _ _ eq_refl)|exact (O 2 _ _ eq_refl)|exact (P 2 _ _ eq_refl)].
   + apply sort_equal;eapply high_equal;[exact M|exact (sort_field _ _ _ _ (right_field _ _ _ _ _ _ ranks))|
       exact (O 1 _ _ eq_refl)|exact (P 1 _ _ eq_refl)|exact (O 3 _ _ eq_refl)|exact (P 3 _ _ eq_refl)].
   + eapply shifted_equal;[exact M| |exact (O 4 _ _ eq_refl)|exact (P 4 _ _ eq_refl)].
     eapply rec;[|exact (right_field _ _ _ _ _ _ spine)|exact (C 0 _ _ eq_refl)|exact (D 0 _ _ eq_refl)].
     eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticCallBounds.forget_successor,left_lt].
     apply right_lt.
   + eapply shifted_equal;[exact M| |exact (O 5 _ _ eq_refl)|exact (P 5 _ _ eq_refl)].
     apply bin_eq;[apply eq_reflexivity|]. eapply rec;[apply right_lt|exact (right_field _ _ _ _ _ _ same)|
       exact (C 1 _ _ eq_refl)|exact (D 1 _ _ eq_refl)].
 - apply bin_eq;[apply eq_reflexivity|]. eapply rec;[apply right_lt|exact (right_field _ _ _ _ _ _ same)|
     exact (C 1 _ _ eq_refl)|exact (D 1 _ _ eq_refl)].
 - apply bin_eq.
   + eapply rec;[apply left_lt|exact (left_field _ _ _ _ _ _ same)|exact (C 0 _ _ eq_refl)|exact (D 0 _ _ eq_refl)].
   + eapply rec;[apply right_lt|exact (right_field _ _ _ _ _ _ same)|exact (C 1 _ _ eq_refl)|exact (D 1 _ _ eq_refl)].
Qed.

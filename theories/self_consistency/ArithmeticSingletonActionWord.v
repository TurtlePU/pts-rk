(** In a history whose first action is the only nonzero digit, every
    selecting substitution is that exact first action. Its cutoff, raw
    argument and decoration can be read back separately. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticCallArguments ArithmeticCheckerProgram ArithmeticOccurrenceRoutes ArithmeticOccurrenceWordSuffix ArithmeticOccurrenceRouteBudget ArithmeticTableAppend.
Module ArithmeticSingletonActionWord.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation ap:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Abbreviation glue:=ArithmeticOccurrenceWordSuffix.matches.
Local Abbreviation join:=ArithmeticOccurrenceWordSuffix.join.
Local Abbreviation one:=(Succ Zero).
Definition lower G v k (P:derives G (Le one k)):derives G (Le v (Mul v k)).
Proof. eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone;exact P]. Defined.
Definition paid G b k prefix r s d w (M:derives G (glue b k prefix r s d w)):derives G (Le prefix w).
Proof. eapply right_equality;[apply symmetry;eapply and_right;exact M|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition impossible G b w Z (S:derives G (Le(Succ w)(Exp b)))(B:derives G (Le(Exp b) w)):derives G Z.
Proof. apply false_elim;eapply imp_elim;[apply successor_impossible|eapply transitive;[exact S|exact B]]. Defined.
Theorem suffix G b k prefix r s d w (M:derives G (glue b k prefix r s d w))(K:derives G (Le one k))(B:derives G (Le(Succ w)(Exp b))):derives G (And (Eq s Zero)(Eq w prefix)).
Proof.
 assert (empty:derives G (Eq s Zero)).
 { eapply or_elim;[exact (discrete G Zero s (zero G s))|apply symmetry,here|].
   eapply impossible;[apply under;exact B|]. eapply right_equality;[apply symmetry,under;eapply and_right;exact M|].
   eapply (transitive _ _ (Exp(Mul b k)));[apply ArithmeticExponentLaws.monotone,lower,under;exact K|].
   eapply (transitive _ _ (Mul(Exp(Mul b k))s));[apply lower,here|apply ArithmeticDigitBounds.extend_left]. }
 apply and_intro;[exact empty|eapply transitivity;[eapply and_right;exact M|]].
 unfold join;eapply transitivity;[apply addition_right,multiplication_right;exact empty|];eapply transitivity;[apply addition_right,arithmetic,multiplication_zero|apply arithmetic,addition_zero].
Qed.
Theorem selecting G b t p k x e r s d w (M:derives G (glue b (Succ t)(ap b t p k x e) r s d w))(B:derives G (Le(Succ w)(Exp b))):derives G (And (Eq t Zero)(And (Eq s Zero)(Eq w (ap b t p k x e)))).
Proof.
 apply and_intro;[|eapply suffix;[exact M|apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact B]].
 eapply or_elim;[exact (discrete G Zero t (zero G t))|apply symmetry,here|].
 eapply impossible;[apply under;exact B|]. eapply transitive;[|apply under;exact (paid _ _ _ _ _ _ _ _ M)].
 eapply (transitive _ _ (Exp(Mul b t)));[apply ArithmeticExponentLaws.monotone,lower,here|].
 eapply (transitive _ _ (Mul(Exp(Mul b t))(code k x e)));[apply lower,ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition at_zero G b t p k x e (T:derives G (Eq t Zero))(P:derives G (Eq p Zero)):derives G (Eq (ap b t p k x e)(code k x e)).
Proof. unfold ap,ArithmeticTableAppend.append;eapply transitivity;[apply addition;[exact P|apply multiplication_left,exponential,multiplication_right;exact T]|].
 eapply transitivity;[apply ArithmeticAdditionOrder.left_zero|];eapply transitivity;[apply multiplication_left,exponential,arithmetic,multiplication_zero|].
 eapply transitivity;[apply multiplication_left,arithmetic,exponent_zero|];eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
Defined.
Theorem identify G k x e K y v (E:derives G (Eq (code k x e)(code K y v))):derives G (And (Eq k K)(And (Eq x y)(Eq e v))).
Proof. pose proof (imp_elim G _ _ (arithmetic G _ (successor_injective _ _)) E) as F;apply and_intro;[exact (ArithmeticCallArguments.argument G Substitute Substitute [k;x;e][K;y;v] 0 F)|apply and_intro;[exact (ArithmeticCallArguments.argument G Substitute Substitute [k;x;e][K;y;v] 1 F)|exact (ArithmeticCallArguments.argument G Substitute Substitute [k;x;e][K;y;v] 2 F)]]. Qed.
End ArithmeticSingletonActionWord.
Print Assumptions ArithmeticSingletonActionWord.selecting.
Print Assumptions ArithmeticSingletonActionWord.identify.

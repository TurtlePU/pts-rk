(** Construct, in EA, the finite observation table that gives different
    answers on every encoded universe and the fresh variable. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFiniteSetActions ArithmeticOriginalModelExistence
 ArithmeticNumericConstructors ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticQuantifierBlocks
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticBoundedBlockMapping.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ManuscriptArithmeticTerminal Require Import FreshTest MarkerPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition test i R :=
 BEx (ArithmeticFiniteSetActions.capacity (Succ (needed i)))
   (And (ObservationProgram.model (shift_term (needed i)) (shift_term R) (Succ index_table) (Var 0))
        (And (accepts (shift_term (needed i)) (Var 0) (sort_input (shift_term i)))
             (Not (accepts (shift_term (needed i)) (Var 0) var0)))).

Lemma table G i R (raw : derives G (ArithmeticCheckerFacts.model index_table R (Succ index_table))) :
 derives G (test i R).
Proof.
 unfold test.
 eapply (ArithmeticBoundedBlockMapping.map_block 1);
   [|exact (ObservationProgram.build_table G (needed i) R (Succ index_table))].
 apply and_intro; [apply here|].
 eapply imp_elim; [eapply imp_elim; [eapply imp_elim; [apply (distinguish _ (shift_term i))|]|]|].
 - pose proof (renaming _ _ S raw) as P. rewrite ArithmeticCheckerFacts.model_rename in P.
   do 2 apply under; exact P.
 - apply here.
 - assert (E : shift_term (needed i) = needed (shift_term i)) by exact (price_ren i S).
   rewrite E; apply ArithmeticOrderDeductions.reflexive.
Qed.

Definition finite i := BEx (ArithmeticFiniteSetActions.capacity (Succ index_table))
 (And (ArithmeticCheckerFacts.model index_table (Var 0) (Succ index_table)) (test (shift_term i) (Var 0))).
Theorem construct G i : derives G (finite i).
Proof.
 unfold finite; eapply (ArithmeticBoundedBlockMapping.map_block 1);
   [|exact (ArithmeticOriginalModelExistence.exists_model G index_table (Succ index_table))].
 apply and_intro; [apply here|apply table,here].
Qed.
Theorem universal : derives [] (All (finite (Var 0))).
Proof. apply all_intro,construct. Qed.
Print Assumptions universal.

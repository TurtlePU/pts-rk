(** Closed EA test at the actual erasures of a universe and the fresh
    variable. The undecoded rank field is arbitrary object arithmetic data. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticNumericConstructors
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticQuantifierBlocks.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ManuscriptArithmeticTerminal Require Import ObserverRows SortObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Definition index_table := invoke Natural [nc 0;Zero].
Definition world := binary GExtend (atom GEmpty) (atom GEmpty).
Definition var0 := unary TVar (nc 0).
Definition selected := nc 1.
Definition dummy := unary TSort (nc 2).
Definition sort_input i := SortObservation.tuple dummy selected [unary TSort i;unary TSort (nc 3);dummy;dummy].
Definition sample i := marker selected world dummy (unary TSort i) (unary TSort (nc 3)) dummy dummy.
Definition needed i := reserve (checked (sample i)).
Definition accepts V H t := BEx V (observes (shift_term V) (shift_term H) (shift_term selected)
       (shift_term world) (shift_term t) (shift_term probe) (Var 0)).

Lemma instantiate V H t d :
 inst d (observes (shift_term V) (shift_term H) (shift_term selected) (shift_term world)
   (shift_term t) (shift_term probe) (Var 0)) = observes V H selected world t probe d.
Proof.
 unfold inst,observes; rewrite fact_subst; cbn [map subst_term replace_zero]; rewrite !instantiate_shift_term;reflexivity.
Qed.

Lemma accept G V H t d (D : derives G (observes V H selected world t probe d)) : derives G (accepts V H t).
Proof.
 eapply (ex_intro _ _ d); unfold inst at 1; cbn [subst_formula subst_term replace_zero]; rewrite instantiate_shift_term.
 apply and_intro.
 - apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ [selected;world;t;probe;d] 4 D).
 - change (derives G (inst d (observes (shift_term V) (shift_term H) (shift_term selected) (shift_term world)
         (shift_term t) (shift_term probe) (Var 0)))); rewrite instantiate;exact D.
Defined.

Lemma rejects G W V R H (Raw : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M : derives G (ObservationProgram.model V R (Succ W) H))
 (N : derives G (fact R (Succ W) Natural [nc 0;Zero])) : derives G (Not (accepts V H var0)).
Proof.
 apply imp_intro; eapply ex_elim; [apply here|].
 pose proof (renaming _ _ S (under _ (accepts V H var0) _ Raw)) as P;
   rewrite ArithmeticCheckerFacts.model_rename in P.
 pose proof (renaming _ _ S (under _ (accepts V H var0) _ M)) as Q;
   rewrite ArgumentSelection.model_rename in Q.
 pose proof (renaming _ _ S (under _ (accepts V H var0) _ N)) as Z;
   rewrite fact_rename in Z.
 eapply fresh_impossible; [apply under;exact P|apply under;exact Q|apply under;exact Z|].
 eapply and_right; apply here.
Defined.

Definition statement i V R H :=
 Imp (ArithmeticCheckerFacts.model index_table R (Succ index_table))
 (Imp (ObservationProgram.model V R (Succ index_table) H)
 (Imp (Le (needed i) V) (And (accepts V H (sort_input i)) (Not (accepts V H var0))))).
Theorem distinguish G i V R H : derives G (statement i V R H).
Proof.
 apply imp_intro,imp_intro,imp_intro.
 match goal with |- derives ?J _ =>
   assert (Raw : derives J (ArithmeticCheckerFacts.model index_table R (Succ index_table))) by (do 2 apply under;apply here);
   assert (M : derives J (ObservationProgram.model V R (Succ index_table) H)) by (apply under,here)
 end.
 pose proof (ArithmeticNumericConstructors.zero _ _ _ Raw (ArithmeticOrderDeductions.reflexive _ _)) as N.
 apply and_intro.
 - apply (accept _ _ _ _ (witness (sample i))); eapply sort_tag; [exact M|exact N|apply here].
 - exact (rejects _ _ _ _ _ Raw M N).
Defined.
Definition sentence := All (All (All (All (statement (Var 3) (Var 2) (Var 1) (Var 0))))).
Theorem universal : derives [] sentence.
Proof. do 4 apply all_intro; apply distinguish. Qed.

Print Assumptions universal.

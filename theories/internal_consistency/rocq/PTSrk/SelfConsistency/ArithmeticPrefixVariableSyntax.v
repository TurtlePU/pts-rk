(** Prefix entries retain actual variable codes and context lookups.
    The witness envelope is independent of the original model carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticPairDeductions.
Module ArithmeticPrefixVariableSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition point B R n D u A a i:=And (Eq u (unary TVar a))
 (And (fact R (Succ B) Natural [a;i]) (And (Le (Succ i) n) (fact R (Succ B) Lookup [D;i;A]))).
Definition entry B R L n D u A:=exists_block 2 L
 (point (up 2 B) (up 2 R) (up 2 n) (up 2 D) (up 2 u) (up 2 A) (Var 1) (Var 0)).
Lemma point_bounded B R n D u A a i : bounded (point B R n D u A a i).
Proof. unfold point;apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply bounded_and;[constructor|apply fact_bounded]]]. Qed.
Lemma entry_bounded B R L n D u A : bounded (entry B R L n D u A).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B R n D u A a i f : rename_formula f (point B R n D u A a i)=
 point (rename_term f B) (rename_term f R) (rename_term f n) (rename_term f D)
 (rename_term f u) (rename_term f A) (rename_term f a) (rename_term f i).
Proof. unfold point;cbn [rename_formula];rewrite unary_rename,!fact_rename;reflexivity. Qed.
Lemma point_subst B R n D u A a i f : subst_formula f (point B R n D u A a i)=
 point (subst_term f B) (subst_term f R) (subst_term f n) (subst_term f D)
 (subst_term f u) (subst_term f A) (subst_term f a) (subst_term f i).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma entry_rename B R L n D u A f : rename_formula f (entry B R L n D u A)=
 entry (rename_term f B) (rename_term f R) (rename_term f L) (rename_term f n)
 (rename_term f D) (rename_term f u) (rename_term f A).
Proof. unfold entry;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma entry_subst B R L n D u A f : subst_formula f (entry B R L n D u A)=
 entry (subst_term f B) (subst_term f R) (subst_term f L) (subst_term f n)
 (subst_term f D) (subst_term f u) (subst_term f A).
Proof. unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B R L n D u A a i (HU:derives G (Le u L)) (HN:derives G (Le n L))
 (HP:derives G (point B R n D u A a i)) : derives G (entry B R L n D u A).
Proof.
 unfold entry;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>i|_=>a end)).
 - intros [|[|j]] Hj;try lia.
   + eapply transitive;[apply forget_successor;eapply and_left;eapply and_right;eapply and_right;exact HP|exact HN].
   + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
     eapply left_equality;[eapply and_left;exact HP|exact HU].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
End ArithmeticPrefixVariableSyntax.
Print Assumptions ArithmeticPrefixVariableSyntax.introduce.

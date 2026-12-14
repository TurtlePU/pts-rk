(** Exhaustive original context lookup yields every typed single-substitution entry. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticDomainDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame
 ArithmeticTypedSingleFresh ArithmeticTypedSingleSuccessor ArithmeticLookupViews ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax.
Module ArithmeticTypedSingleEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Definition output H r n D A u E i B:=ArithmeticTypedEnvironmentSyntax.witness (new_source H) (target H) r (Succ n)
 (binary GExtend D A) n D (binary GExtend E u) i B.
Lemma output_rename H r n D A u E i B f : rename_formula f (output H r n D A u E i B)=
 output (rename_parameters f H) (rename_term f r) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f u) (rename_term f E) (rename_term f i) (rename_term f B).
Proof. unfold output;rewrite ArithmeticTypedEnvironmentSyntax.witness_rename;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma output_subst H r n D A u E i B f : subst_formula f (output H r n D A u E i B)=
 output (subst_parameters f H) (subst_term f r) (subst_term f n) (subst_term f D)
 (subst_term f A) (subst_term f u) (subst_term f E) (subst_term f i) (subst_term f B).
Proof. unfold output;rewrite ArithmeticTypedEnvironmentSyntax.witness_subst;cbn [subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition index_equal G H r n D A u E i B j (HI:derives G (Eq i j))
 (HW:derives G (output H r n D A u E i B)) : derives G (output H r n D A u E j B).
Proof.
 pose proof (eq_subst G i j (output (rename_parameters Datatypes.S H) (shift_term r) (shift_term n)
  (shift_term D) (shift_term A) (shift_term u) (shift_term E) (Var 0) (shift_term B))) as HE.
 unfold inst in HE;rewrite !output_subst,!parameters_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE HI HW).
Defined.
Definition from_lookup G H r n D A u a av E i B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HI:derives G (Le (Succ i) (Succ n)))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) (binary GExtend D A) i B)) :
 derives G (output H r n D A u E i B).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HF) as PF;unfold raise in PF;rewrite frame_rename in PF.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G _ _ D A i B
  (ArithmeticHereditaryNormalSetup.original_model G (new_source H) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) (models G H HM))) HL)| |].
 - eapply index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply ArithmeticTypedSingleFresh.construct;
   [apply under;exact HM|apply under;exact HF|eapply and_right;apply here].
 - eapply eliminate;[|apply here].
   unfold raise;rewrite output_rename.
   eapply index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply (ArithmeticTypedSingleSuccessor.construct _ (up_parameters 2 H));
   [apply under;refine (weaken _ _ _ _ PM);apply context_inclusion;intros Z HZ;right;exact HZ|
    apply under;refine (weaken _ _ _ _ PF);apply context_inclusion;intros Z HZ;right;exact HZ|
    |eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
   apply reflects;eapply left_equality;
   [apply ArithmeticEquality.successor;eapply and_left;apply here|
    apply under;refine (weaken _ _ _ _ PI);apply context_inclusion;intros Z HZ;right;exact HZ].
Defined.
Definition construct G H r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) : derives G
 (ArithmeticTypedEnvironmentSyntax.entries (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HF) as PF;unfold raise in PF;rewrite frame_rename in PF.
 unfold ArithmeticTypedEnvironmentSyntax.entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_lookup _ (up_parameters 2 H));[relax PM|relax PF|apply under,here|apply here].
Defined.
End ArithmeticTypedSingleEntries.
Print Assumptions ArithmeticTypedSingleEntries.construct.


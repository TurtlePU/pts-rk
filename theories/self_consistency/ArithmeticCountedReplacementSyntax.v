(** One original replacement reduction with two actual bounded offsets, original base scopes and current scopes. The shared base context plus offset depth records the exact current context. This bounded data invariant contains no current reduction or substitution-totality premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticHeadReplacementSyntax ArithmeticStandardOffsetSetup ArithmeticStandardProgram ArithmeticWitnessAssignments.
Module ArithmeticCountedReplacementSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup.
Definition base_scope P n t:=fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;t].
Lemma base_scope_bounded P n t : bounded (base_scope P n t).
Proof. apply fact_bounded. Qed.
Lemma base_scope_rename P n t f : rename_formula f (base_scope P n t)=base_scope (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold base_scope;rewrite fact_rename;reflexivity. Qed.
Lemma base_scope_subst P n t f : subst_formula f (base_scope P n t)=base_scope (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold base_scope;rewrite fact_subst;reflexivity. Qed.
Definition current_scope P n t:=fact (raw_scope_table P) (Succ (raw_scope_bound P)) Scope [n;t].
Lemma current_scope_bounded P n t : bounded (current_scope P n t).
Proof. apply fact_bounded. Qed.
Lemma current_scope_rename P n t f : rename_formula f (current_scope P n t)=current_scope (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold current_scope;rewrite fact_rename;reflexivity. Qed.
Lemma current_scope_subst P n t f : subst_formula f (current_scope P n t)=current_scope (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold current_scope;rewrite fact_subst;reflexivity. Qed.
Definition offset P d t u:=ArithmeticOffsetShiftProgram.fact (raw_offset_table P) (Succ (raw_offset_bound P)) Zero d t u.
Lemma offset_bounded P d t u : bounded (offset P d t u).
Proof. apply ArithmeticOffsetShiftProgram.fact_bounded. Qed.
Lemma offset_rename P d t u f : rename_formula f (offset P d t u)=offset (rename_parameters f P) (rename_term f d) (rename_term f t) (rename_term f u).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma offset_subst P d t u f : subst_formula f (offset P d t u)=offset (subst_parameters f P) (subst_term f d) (subst_term f t) (subst_term f u).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Definition base_standard P n t j u:=ArithmeticStandardProgram.fact (replacement_bound P) (ArithmeticStandardOffsetSetup.old_standard_table (offset_setup P)) n t j u.
Lemma base_standard_bounded P n t j u : bounded (base_standard P n t j u).
Proof. apply ArithmeticStandardProgram.fact_bounded. Qed.
Lemma base_standard_rename P n t j u f : rename_formula f (base_standard P n t j u)=base_standard (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold base_standard;rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma base_standard_subst P n t j u f : subst_formula f (base_standard P n t j u)=base_standard (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold base_standard;rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Definition point P n u v l n0 w z d:=And (base_scope P n0 w) (And (base_scope P n0 z) (And (base_standard P n0 w l z) (And (offset P d w u) (And (offset P d z v) (And (Eq n (Add n0 d)) (And (current_scope P n u) (And (current_scope P n v) (Eq Zero Zero)))))))).
Definition valid P n u v l:=exists_block 4 (raw_offset_bound P)
 (point (up_parameters 4 P) (up 4 n) (up 4 u) (up 4 v) (up 4 l) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P n u v l n0 w z d : bounded (point P n u v l n0 w z d).
Proof. unfold point;apply bounded_and;[apply base_scope_bounded|];apply bounded_and;[apply base_scope_bounded|];apply bounded_and;[apply base_standard_bounded|];apply bounded_and;[apply offset_bounded|];apply bounded_and;[apply offset_bounded|];apply bounded_and;[constructor|];apply bounded_and;[apply current_scope_bounded|];apply bounded_and;[apply current_scope_bounded|];constructor. Qed.
Lemma valid_bounded P n u v l : bounded (valid P n u v l).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P n u v l n0 w z d f : rename_formula f (point P n u v l n0 w z d)=point (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f v) (rename_term f l) (rename_term f n0) (rename_term f w) (rename_term f z) (rename_term f d).
Proof. unfold point;cbn [rename_formula];rewrite !base_scope_rename,!current_scope_rename,!offset_rename,!base_standard_rename;reflexivity. Qed.
Lemma valid_rename P n u v l f : rename_formula f (valid P n u v l)=valid (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f v) (rename_term f l).
Proof. unfold valid;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P n u v l n0 w z d f : subst_formula f (point P n u v l n0 w z d)=point (subst_parameters f P) (subst_term f n) (subst_term f u) (subst_term f v) (subst_term f l) (subst_term f n0) (subst_term f w) (subst_term f z) (subst_term f d).
Proof. unfold point;cbn [subst_formula];rewrite !base_scope_subst,!current_scope_subst,!offset_subst,!base_standard_subst;reflexivity. Qed.
Lemma valid_subst P n u v l f : subst_formula f (valid P n u v l)=valid (subst_parameters f P) (subst_term f n) (subst_term f u) (subst_term f v) (subst_term f l).
Proof. unfold valid;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition left_base G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (base_scope P n0 w).
Proof. eapply and_left;exact HP. Defined.
Definition right_base G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (base_scope P n0 z).
Proof. eapply and_left;eapply and_right;exact HP. Defined.
Definition base_path G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (base_standard P n0 w l z).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HP. Defined.
Definition left_offset G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (offset P d w u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HP. Defined.
Definition right_offset G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (offset P d z v).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP. Defined.
Definition context G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (Eq n (Add n0 d)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP. Defined.
Definition left_scope G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (current_scope P n u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP. Defined.
Definition right_scope G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (current_scope P n v).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP. Defined.
Definition point_intro G P n u v l n0 w z d
 (H0:derives G (base_scope P n0 w))
 (H1:derives G (base_scope P n0 z))
 (H2:derives G (base_standard P n0 w l z))
 (H3:derives G (offset P d w u))
 (H4:derives G (offset P d z v))
 (H5:derives G (Eq n (Add n0 d)))
 (H6:derives G (current_scope P n u))
 (H7:derives G (current_scope P n v)) : derives G (point P n u v l n0 w z d).
Proof. unfold point;apply and_intro;[exact H0|];apply and_intro;[exact H1|];apply and_intro;[exact H2|];apply and_intro;[exact H3|];apply and_intro;[exact H4|];apply and_intro;[exact H5|];apply and_intro;[exact H6|];apply and_intro;[exact H7|];apply eq_reflexivity. Defined.

Definition depth G P n u v l n0 w z d (HP:derives G (point P n u v l n0 w z d)) : derives G (Le d n).
Proof. eapply right_equality;[apply symmetry;exact (context G P n u v l n0 w z d HP)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition introduce G P n u v l n0 w z d (HM:derives G (conditions P)) (HP:derives G (point P n u v l n0 w z d)) : derives G (valid P n u v l).
Proof.
 unfold valid;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun x=>match x with 0=>d|1=>z|2=>w|_=>n0 end)).
 - intros [|[|[|[|x]]]] HX;try lia.
   + apply reflects;exact (field_bound G (raw_offset_table P) (Succ (raw_offset_bound P)) Shift [Zero;d;w;u] 1 (left_offset G P n u v l n0 w z d HP)).
   + eapply transitive;[apply reflects;exact (field_bound G (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;z] 1 (right_base G P n u v l n0 w z d HP))|exact (ArithmeticHeadReplacementSyntax.source_to_offset G (head_setup P) (head_conditions G P HM))].
   + eapply transitive;[apply reflects;exact (field_bound G (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w] 1 (left_base G P n u v l n0 w z d HP))|exact (ArithmeticHeadReplacementSyntax.source_to_offset G (head_setup P) (head_conditions G P HM))].
   + eapply transitive;[apply reflects;exact (field_bound G (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w] 0 (left_base G P n u v l n0 w z d HP))|exact (ArithmeticHeadReplacementSyntax.source_to_offset G (head_setup P) (head_conditions G P HM))].
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];exact HP.
Defined.

End ArithmeticCountedReplacementSyntax.

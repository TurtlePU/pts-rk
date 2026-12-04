(** The bounded invariant indexes an existing reverse history by elapsed
    forward steps. The counting model and its capacity remain fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
Module ArithmeticNormalHistoryNodeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.

Definition domain M:=Exp (width M).
Lemma domain_rename M rho : rename_term rho (domain M)=domain (rename_term rho M).
Proof. reflexivity. Qed.
Lemma domain_subst M sigma : subst_term sigma (domain M)=domain (subst_term sigma M).
Proof. reflexivity. Qed.
Definition point M C H b L l j i t:=Imp (Eq (Add i j) l)
 (Imp (digitF L (width M) i t) (entry C H b j t)).
Definition at_time M C H b L l j:=ArithmeticBoundedQuantifierBlocks.alls 2 (domain M)
 (point (up 2 M) (up 2 C) (up 2 H) (up 2 b) (up 2 L) (up 2 l) (up 2 j) (Var 1) (Var 0)).
Definition property M C H b L l:=at_time (shift_term M) (shift_term C) (shift_term H)
 (shift_term b) (shift_term L) (shift_term l) (Var 0).
Lemma point_rename M C H b L l j i t rho : rename_formula rho (point M C H b L l j i t)=
 point (rename_term rho M) (rename_term rho C) (rename_term rho H) (rename_term rho b)
 (rename_term rho L) (rename_term rho l) (rename_term rho j) (rename_term rho i) (rename_term rho t).
Proof. unfold point;cbn [rename_formula rename_term];rewrite bounded_digit_rename,entry_rename;reflexivity. Qed.
Lemma point_subst M C H b L l j i t sigma : subst_formula sigma (point M C H b L l j i t)=
 point (subst_term sigma M) (subst_term sigma C) (subst_term sigma H) (subst_term sigma b)
 (subst_term sigma L) (subst_term sigma l) (subst_term sigma j) (subst_term sigma i) (subst_term sigma t).
Proof. unfold point;cbn [subst_formula subst_term];rewrite bounded_digit_subst,entry_subst;reflexivity. Qed.
Lemma at_rename M C H b L l j rho : rename_formula rho (at_time M C H b L l j)=
 at_time (rename_term rho M) (rename_term rho C) (rename_term rho H) (rename_term rho b)
 (rename_term rho L) (rename_term rho l) (rename_term rho j).
Proof. unfold at_time;rewrite all_block_rename,point_rename,domain_rename,!up_rename;reflexivity. Qed.
Lemma at_subst M C H b L l j sigma : subst_formula sigma (at_time M C H b L l j)=
 at_time (subst_term sigma M) (subst_term sigma C) (subst_term sigma H) (subst_term sigma b)
 (subst_term sigma L) (subst_term sigma l) (subst_term sigma j).
Proof. unfold at_time;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,domain_subst,!lifted_up;reflexivity. Qed.
Lemma point_bounded M C H b L l j i t : bounded (point M C H b L l j i t).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply digit_bounded|apply entry_bounded]]. Qed.
Lemma at_bounded M C H b L l j : bounded (at_time M C H b L l j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma property_inst M C H b L l j : inst j (property M C H b L l)=at_time M C H b L l j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next M C H b L l : subst_formula next_subst (property M C H b L l)=
 at_time (shift_term M) (shift_term C) (shift_term H) (shift_term b) (shift_term L) (shift_term l) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,!next_shift;reflexivity. Qed.
Definition digit_range G L w i t (HD:derives G (digitF L w i t)) : derives G (Le t (Exp w)).
Proof.
 change (derives G (exists_block 3 L (ArithmeticBoundedDigits.body L w i t))) in HD.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HD].
 unfold raise;cbn [rename_formula rename_term];apply forget_successor;do 3 eapply and_right;apply here.
Defined.
Definition use_at G M C H b L l j i t (HA:derives G (at_time M C H b L l j))
 (HI:derives G (Le i M)) (HE:derives G (Eq (Add i j) l))
 (HD:derives G (digitF L (width M) i t)) : derives G (entry C H b j t).
Proof.
 pose (f:=fun z=>match z with 0=>t|_=>i end).
 assert (HB:forall z,z<2->derives G (Le (f z) (domain M))).
 { intros [|[|z]] Hz;try lia;unfold f,domain.
 - eapply digit_range;exact HD.
 - eapply transitive;[exact HI|eapply transitive;[apply successor_right,reflexive|apply forget_successor,ArithmeticExponentLaws.lower]]. }
 pose proof (assigned 2 G (domain M) _ f HB HA) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D HE) HD).
Defined.
End ArithmeticNormalHistoryNodeSyntax.
Print Assumptions ArithmeticNormalHistoryNodeSyntax.use_at.

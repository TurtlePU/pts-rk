(** Bounded path-length induction for actual readback construction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticHeadReadbackOutput.
Module ArithmeticHeadReadbackSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticHeadReadbackOutput.ArithmeticHeadReadbackOutput.
Definition point V H M U B j n t u k v:=Imp (ArithmeticHeadPathProgram.fact V H n t j u)
 (Imp (Le (Add j k) B) (Imp (certificate B M U n u k v) (certificate B M U n t (Add j k) v))).
Definition at_code V H M U B j:=alls 5 B
 (point (up 5 V) (up 5 H) (up 5 M) (up 5 U) (up 5 B) (up 5 j) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property V H M U B:=at_code (shift_term V) (shift_term H) (shift_term M) (shift_term U) (shift_term B) (Var 0).
Lemma point_bounded V H M U B j n t u k v : bounded (point V H M U B j n t u k v).
Proof. apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply bounded_imp;[constructor|apply bounded_imp;apply certificate_bounded]]. Qed.
Lemma at_bounded V H M U B j : bounded (at_code V H M U B j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V H M U B j n t u k v f : rename_formula f (point V H M U B j n t u k v)=
 point (rename_term f V) (rename_term f H) (rename_term f M) (rename_term f U) (rename_term f B) (rename_term f j) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f k) (rename_term f v).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticHeadPathProgram.fact_rename,!certificate_rename;reflexivity. Qed.
Lemma point_subst V H M U B j n t u k v f : subst_formula f (point V H M U B j n t u k v)=
 point (subst_term f V) (subst_term f H) (subst_term f M) (subst_term f U) (subst_term f B) (subst_term f j) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f k) (subst_term f v).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticHeadPathProgram.fact_subst,!certificate_subst;reflexivity. Qed.
Lemma at_rename V H M U B j f : rename_formula f (at_code V H M U B j)=
 at_code (rename_term f V) (rename_term f H) (rename_term f M) (rename_term f U) (rename_term f B) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V H M U B j f : subst_formula f (at_code V H M U B j)=
 at_code (subst_term f V) (subst_term f H) (subst_term f M) (subst_term f U) (subst_term f B) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V H M U B j : inst j (property V H M U B)=at_code V H M U B j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V H M U B f : rename_formula (lift_rename f) (property V H M U B)=
 property (rename_term f V) (rename_term f H) (rename_term f M) (rename_term f U) (rename_term f B).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V H M U B : past (property V H M U B)=
 before (property (shift_term V) (shift_term H) (shift_term M) (shift_term U) (shift_term B)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V H M U B j n t u k v (HP:derives G (at_code V H M U B j))
 (HC:derives G (Le V B)) (HV:derives G (Le v B))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HK:derives G (Le (Add j k) B)) (HR:derives G (certificate B M U n u k v)) :
 derives G (certificate B M U n t (Add j k) v).
Proof.
 pose (a:=fun z=>match z with 0=>v|1=>k|2=>u|3=>t|_=>n end).
 assert (HB:forall z,z<5->derives G (Le (a z) B)).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
   - exact HV.
   - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact HK].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 3 HF)|exact HC].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 1 HF)|exact HC].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 0 HF)|exact HC]. }
 pose proof (assigned 5 G B _ a HB HP) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K HF) HK) HR).
Defined.
Definition prior_value G V H M U B j i (HP:derives G (before (property V H M U B) j))
 (HI:derives G (Le (Succ i) j)) : derives G (at_code V H M U B i).
Proof. pose proof (use_row G _ j i HP HI) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticHeadReadbackSyntax.
Print Assumptions ArithmeticHeadReadbackSyntax.use_at.

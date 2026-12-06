(** Joint raw-code induction for Normal and AtomicNormal recovery. The query
    ceiling is data-sized and independent of the source model carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds.
Module ArithmeticRawNormalRecoverySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Definition limit D:=Add (query Normal [D;D]) (query AtomicNormal [D;D]).
Lemma limit_rename D rho : rename_term rho (limit D)=limit (rename_term rho D).
Proof. unfold limit,query;cbn [rename_term];rewrite !invoke_rename;reflexivity. Qed.
Lemma limit_subst D sigma : subst_term sigma (limit D)=limit (subst_term sigma D).
Proof. unfold limit,query;cbn [subst_term];rewrite !invoke_subst;reflexivity. Qed.
Definition head_bound G normal D Z n t (HC:derives G (Le (limit D) Z))
 (HB:derives G (Le (invoke Scope [n;t]) D)) : derives G (Le (query (normal_op normal) [n;t]) Z).
Proof.
 assert (BN:derives G (Le n D)) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [n;t] 0)|exact HB]).
 assert (BT:derives G (Le t D)) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [n;t] 1)|exact HB]).
 eapply transitive;[|exact HC].
 eapply transitive with (t:=query (normal_op normal) [D;D]).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact BN|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact BT|apply reflexive].
 - destruct normal;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition point normal V T W U Z Q D t n:=Imp (fact T (Succ V) (slot (normal_op normal)) [n;t])
 (Imp (fact U (Succ W) Scope [n;t]) (Imp (Le (invoke Scope [n;t]) D) (fact Q (Succ Z) (slot (normal_op normal)) [n;t]))).
Definition at_code normal V T W U Z Q D t:=alls 1 V
 (point normal (up 1 V) (up 1 T) (up 1 W) (up 1 U) (up 1 Z) (up 1 Q) (up 1 D) (up 1 t) (Var 0)).
Definition joint V T W U Z Q D t:=And (at_code true V T W U Z Q D t) (at_code false V T W U Z Q D t).
Definition property V T W U Z Q D:=joint (shift_term V) (shift_term T) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q) (shift_term D) (Var 0).
Lemma point_bounded normal V T W U Z Q D t n : bounded (point normal V T W U Z Q D t n).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]]. Qed.
Lemma at_bounded normal V T W U Z Q D t : bounded (at_code normal V T W U Z Q D t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded V T W U Z Q D t : bounded (joint V T W U Z Q D t).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma point_rename normal V T W U Z Q D t n rho : rename_formula rho (point normal V T W U Z Q D t n)=point normal (rename_term rho V) (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q) (rename_term rho D) (rename_term rho t) (rename_term rho n).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst normal V T W U Z Q D t n rho : subst_formula rho (point normal V T W U Z Q D t n)=point normal (subst_term rho V) (subst_term rho T) (subst_term rho W) (subst_term rho U) (subst_term rho Z) (subst_term rho Q) (subst_term rho D) (subst_term rho t) (subst_term rho n).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename normal V T W U Z Q D t rho : rename_formula rho (at_code normal V T W U Z Q D t)=at_code normal (rename_term rho V) (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q) (rename_term rho D) (rename_term rho t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma at_subst normal V T W U Z Q D t rho : subst_formula rho (at_code normal V T W U Z Q D t)=at_code normal (subst_term rho V) (subst_term rho T) (subst_term rho W) (subst_term rho U) (subst_term rho Z) (subst_term rho Q) (subst_term rho D) (subst_term rho t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma joint_rename V T W U Z Q D t rho : rename_formula rho (joint V T W U Z Q D t)=joint (rename_term rho V) (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q) (rename_term rho D) (rename_term rho t).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst V T W U Z Q D t rho : subst_formula rho (joint V T W U Z Q D t)=joint (subst_term rho V) (subst_term rho T) (subst_term rho W) (subst_term rho U) (subst_term rho Z) (subst_term rho Q) (subst_term rho D) (subst_term rho t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst V T W U Z Q D t : inst t (property V T W U Z Q D)=joint V T W U Z Q D t.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T W U Z Q D rho : rename_formula (lift_rename rho) (property V T W U Z Q D)=
 property (rename_term rho V) (rename_term rho T) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q) (rename_term rho D).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T W U Z Q D : past (property V T W U Z Q D)=
 before (property (shift_term V) (shift_term T) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G normal V T W U Z Q D t n (HA:derives G (at_code normal V T W U Z Q D t))
 (HF:derives G (fact T (Succ V) (slot (normal_op normal)) [n;t]))
 (HS:derives G (fact U (Succ W) Scope [n;t])) (HB:derives G (Le (invoke Scope [n;t]) D)) :
 derives G (fact Q (Succ Z) (slot (normal_op normal)) [n;t]).
Proof.
 assert (BN:forall z,z<1->derives G (Le ((fun _=>n) z) V)).
 { intros z Hz;apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ V) (slot (normal_op normal)) [n;t] 0 HF). }
 pose proof (assigned 1 G V _ (fun _=>n) BN HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ K HF) HS) HB).
Defined.
Definition prior G normal V T W U Z Q D t a (HP:derives G (before (property V T W U Z Q D) t))
 (HA:derives G (Le (Succ a) t)) : derives G (at_code normal V T W U Z Q D a).
Proof. pose proof (use_row G _ t a HP HA) as K;rewrite property_inst in K.
 destruct normal;[eapply and_left;exact K|eapply and_right;exact K]. Defined.
End ArithmeticRawNormalRecoverySyntax.
Print Assumptions ArithmeticRawNormalRecoverySyntax.use_at.
Print Assumptions ArithmeticRawNormalRecoverySyntax.head_bound.

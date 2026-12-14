(** Bounded strong-induction interface for mass envelopes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticLocalAssignments
 ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticPrefixRules
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCertificateMassProgram ArithmeticCertificateMassEnvelope.
Module ArithmeticCertificateMassSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram
 ArithmeticCertificateMassEnvelope.ArithmeticCertificateMassEnvelope.

Definition point V H s c:=Imp (fact V H c s) (holds s c).
Definition at_mass V H s:=alls 1 V (point (up 1 V) (up 1 H) (up 1 s) (Var 0)).
Definition property V H:=at_mass (shift_term V) (shift_term H) (Var 0).
Lemma point_bounded V H s c : bounded (point V H s c).
Proof. apply bounded_imp;[apply fact_bounded|apply holds_bounded]. Qed.
Lemma at_bounded V H s : bounded (at_mass V H s).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V H s c f : rename_formula f (point V H s c)=
 point (rename_term f V) (rename_term f H) (rename_term f s) (rename_term f c).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,holds_rename;reflexivity. Qed.
Lemma point_subst V H s c f : subst_formula f (point V H s c)=
 point (subst_term f V) (subst_term f H) (subst_term f s) (subst_term f c).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,holds_subst;reflexivity. Qed.
Lemma at_rename V H s f : rename_formula f (at_mass V H s)=at_mass (rename_term f V) (rename_term f H) (rename_term f s).
Proof. unfold at_mass;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V H s f : subst_formula f (at_mass V H s)=at_mass (subst_term f V) (subst_term f H) (subst_term f s).
Proof. unfold at_mass;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V H s : inst s (property V H)=at_mass V H s.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V H f : rename_formula (lift_rename f) (property V H)=property (rename_term f V) (rename_term f H).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V H : past (property V H)=before (property (shift_term V) (shift_term H)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V H s c (HA:derives G (at_mass V H s)) (HF:derives G (fact V H c s)) : derives G (holds s c).
Proof.
 pose (a:=fun _ : nat=>c).
 assert (HB:forall z,z<1->derives G (Le (a z) V)).
 { intros z HZ;unfold a;apply reflects;exact (field_bound G H (Succ V) Context [c;s] 0 HF). }
 pose proof (assigned 1 G V _ a HB HA) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ K HF).
Defined.
Definition prior_value G V H s a (HP:derives G (before (property V H) s))
 (HA:derives G (Le (Succ a) s)) : derives G (at_mass V H a).
Proof. pose proof (use_row G _ s a HP HA) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticCertificateMassSyntax.

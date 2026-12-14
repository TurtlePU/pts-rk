(** Export the actual substitution and readback into the supplied destination
    models. Temporary source models and their witnesses disappear. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHornModelSubstitution ArithmeticModelCarrier ArithmeticReadbackWitness
 ArithmeticTermTowerBounds ArithmeticElementaryForwardCapacity
 ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementarySubstitutionReadbackSyntax
 ArithmeticElementaryReplacementSquareSyntax ArithmeticElementaryReadbackNaturality
 ArithmeticElementaryNormalTypeNaturality.
Module ArithmeticElementaryNaturalityResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point B R V T n u t v a:=And (fact R (Succ B) Substitute [Zero;u;t;a])
 (And (fact R (Succ B) Scope [n;a]) (ArithmeticReadbackWitness.witness V T n a v)).
Definition result B R V T n u t v:=BEx B
 (point (shift_term B) (shift_term R) (shift_term V) (shift_term T)
 (shift_term n) (shift_term u) (shift_term t) (shift_term v) (Var 0)).
Lemma point_rename B R V T n u t v a rho : rename_formula rho (point B R V T n u t v a)=
 point (rename_term rho B) (rename_term rho R) (rename_term rho V) (rename_term rho T)
 (rename_term rho n) (rename_term rho u) (rename_term rho t) (rename_term rho v) (rename_term rho a).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,ArithmeticReadbackWitness.witness_rename;reflexivity. Qed.
Lemma result_rename B R V T n u t v rho : rename_formula rho (result B R V T n u t v)=
 result (rename_term rho B) (rename_term rho R) (rename_term rho V) (rename_term rho T)
 (rename_term rho n) (rename_term rho u) (rename_term rho t) (rename_term rho v).
Proof. unfold result,BEx;cbn [rename_formula];rewrite point_rename;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Lemma witness_subst V T n t v sigma : subst_formula sigma (ArithmeticReadbackWitness.witness V T n t v)=
 ArithmeticReadbackWitness.witness (subst_term sigma V) (subst_term sigma T) (subst_term sigma n) (subst_term sigma t) (subst_term sigma v).
Proof. unfold ArithmeticReadbackWitness.witness,BEx,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite fact_subst;cbn [subst_term map];rewrite !lift_shift;reflexivity. Qed.
Lemma point_subst B R V T n u t v a sigma : subst_formula sigma (point B R V T n u t v a)=
 point (subst_term sigma B) (subst_term sigma R) (subst_term sigma V) (subst_term sigma T)
 (subst_term sigma n) (subst_term sigma u) (subst_term sigma t) (subst_term sigma v) (subst_term sigma a).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,witness_subst;reflexivity. Qed.
Definition introduce G B R V T n u t v a (HP:derives G (point B R V T n u t v a)) :
 derives G (result B R V T n u t v).
Proof.
 apply (ex_intro _ _ a);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[|exact HP].
 apply reflects;exact (field_bound G R (Succ B) Substitute [Zero;u;t;a] 3 (and_left _ _ _ HP)).
Defined.
Definition source_cover G f (HD:derives G (ArithmeticElementarySubstitutionSquareSyntax.destination f)) :
 derives G (Le (f 2) (f 15)).
Proof.
 eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HD)))].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTermTowerBounds.increasing].
Defined.
Definition readback G f a (HR:derives G (ArithmeticElementarySubstitutionSquareSyntax.readback f a)) :
 derives G (ArithmeticReadbackWitness.witness (f 17) (f 18) (f 7) a (f 14)).
Proof.
 unfold ArithmeticElementarySubstitutionSquareSyntax.readback in HR;eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite ArithmeticReadbackWitness.witness_rename.
 eapply ArithmeticReadbackWitness.introduce;eapply and_right;apply here.
Defined.
Definition from_answer G f a
 (HM:derives G (model (f 2) (f 3) (Succ (f 2))))
 (HD:derives G (ArithmeticElementarySubstitutionSquareSyntax.destination f))
 (HA:derives G (ArithmeticElementarySubstitutionSquareSyntax.answer f a)) :
 derives G (result (f 15) (f 16) (f 17) (f 18) (f 7) (f 11) (f 9) (f 14)).
Proof.
 eapply introduce;apply and_intro.
 - exact (ArithmeticModelCarrier.original_fact G (f 2) (f 15) (f 3) (f 16)
 Substitute [Zero;f 11;f 9;a] (source_cover G f HD) HM (and_left _ _ _ HD) (and_left _ _ _ HA)).
 - apply and_intro.
   + exact (ArithmeticModelCarrier.original_fact G (f 2) (f 15) (f 3) (f 16)
     Scope [f 7;a] (source_cover G f HD) HM (and_left _ _ _ HD) (and_left _ _ _ (and_right _ _ _ HA))).
   + exact (readback G f a (and_right _ _ _ (and_right _ _ _ HA))).
Defined.
Definition from_square G f
 (HM:derives G (model (f 2) (f 3) (Succ (f 2))))
 (HD:derives G (ArithmeticElementarySubstitutionSquareSyntax.destination f))
 (HS:derives G (ArithmeticElementarySubstitutionSquareSyntax.output f)) :
 derives G (result (f 15) (f 16) (f 17) (f 18) (f 7) (f 11) (f 9) (f 14)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite ArithmeticElementarySubstitutionSquareSyntax.destination_rename in PD.
 unfold ArithmeticElementarySubstitutionSquareSyntax.output in HS;eapply ex_elim;[exact HS|].
 unfold shift_formula;rewrite result_rename.
 eapply (from_answer _ (fun z=>shift_term (f z)) (Var 0));[relax PM|relax PD|eapply and_right;apply here].
Defined.
Definition from_point G f P
 (HD:derives G (ArithmeticElementarySubstitutionReadbackSyntax.destination f))
 (HP:derives G (ArithmeticElementarySubstitutionReadbackSyntax.point f P)) :
 derives G (result (f 24) (f 25) (f 26) (f 27) (f 14) (f 19) (f 16) (f 22)).
Proof.
 exact (from_square G (ArithmeticElementarySubstitutionReadbackSyntax.parameters f Zero P Zero Zero Zero)
 (and_left _ _ _ HP) HD (and_right _ _ _ HP)).
Defined.
Definition from_package G f
 (HD:derives G (ArithmeticElementarySubstitutionReadbackSyntax.destination f))
 (HP:derives G (ArithmeticElementarySubstitutionReadbackSyntax.package f)) :
 derives G (result (f 24) (f 25) (f 26) (f 27) (f 14) (f 19) (f 16) (f 22)).
Proof.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite ArithmeticElementarySubstitutionReadbackSyntax.destination_rename in PD.
 unfold ArithmeticElementarySubstitutionReadbackSyntax.package in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite result_rename.
 eapply (from_point _ (fun z=>shift_term (f z)) (Var 0));[relax PD|eapply and_right;apply here].
Defined.
Definition construct G Q f (HI:derives G (ArithmeticElementaryNormalTypeNaturality.inputs Q f)) :
 derives G (result (f 15) (f 16) (f 17) (f 18) (f 0) (f 9) (f 8) (f 10)).
Proof.
 exact (from_package G (ArithmeticElementaryReplacementSquareSyntax.square
 (ArithmeticElementaryReadbackNaturality.instance
 (ArithmeticElementaryNormalTypeNaturality.instance Q f Zero Zero Zero Zero)) Zero (fun _=>Zero))
 (ArithmeticElementaryNormalTypeNaturality.destination_models G Q f HI)
 (ArithmeticElementaryNormalTypeNaturality.construct G Q f HI)).
Defined.
End ArithmeticElementaryNaturalityResult.
Print Assumptions ArithmeticElementaryNaturalityResult.construct.

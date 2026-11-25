(** Construct the small identity as well as the completed typed single
    environment. Its witness bound is the original identity syntax carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations
 ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironmentCompletion
 ArithmeticTypedSingleSetup ArithmeticTypedSingleConstruction ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticContextInsertionSyntax.
Module ArithmeticTypedSinglePackage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Definition point H r n D A u E:=And (ArithmeticIdentityReplaceSyntax.identity (identity H) n E)
 (ArithmeticTypedEnvironmentCompletion.complete (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Definition result H r n D A u:=BEx (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))
 (point (rename_parameters Datatypes.S H) (shift_term r) (shift_term n) (shift_term D) (shift_term A) (shift_term u) (Var 0)).
Lemma point_bounded H r n D A u E : bounded (point H r n D A u E).
Proof. apply bounded_and;[apply fact_bounded|apply ArithmeticTypedEnvironmentCompletion.complete_bounded]. Qed.
Lemma result_bounded H r n D A u : bounded (result H r n D A u).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename H r n D A u E f : rename_formula f (point H r n D A u E)=
 point (rename_parameters f H) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f u) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticIdentityReplaceSyntax.identity_rename,
 ArithmeticTypedEnvironmentCompletion.complete_rename;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_subst H r n D A u E f : subst_formula f (point H r n D A u E)=
 point (subst_parameters f H) (subst_term f r) (subst_term f n) (subst_term f D) (subst_term f A) (subst_term f u) (subst_term f E).
Proof. unfold point,ArithmeticIdentityReplaceSyntax.identity;cbn [subst_formula];rewrite fact_subst,
 ArithmeticTypedEnvironmentCompletion.complete_subst;cbn [subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma setup_shift H f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S H)=
 rename_parameters Datatypes.S (rename_parameters f H).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma result_rename H r n D A u f : rename_formula f (result H r n D A u)=
 result (rename_parameters f H) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,setup_shift,!rename_shift;reflexivity. Qed.
Definition introduce G H r n D A u E
 (HI:derives G (ArithmeticIdentityReplaceSyntax.identity (identity H) n E))
 (HE:derives G (ArithmeticTypedEnvironmentCompletion.complete (new_source H) (target H) r (Succ n)
 (binary GExtend D A) n D (binary GExtend E u))) : derives G (result H r n D A u).
Proof. apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero];
 rewrite point_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero];
 apply and_intro;[exact (ArithmeticIdentityReplaceOperations.identity_code G (identity H) n E HI)|apply and_intro;assumption]. Defined.
Definition construct G H r n D A u a av
 (HM:derives G (conditions H))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n A))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D u A))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n u))
 (HA:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H))
 (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]))
 (BR:derives G (Le av r)) (BW:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))) :
 derives G (result H r n D A u).
Proof.
 assert (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound (identity H)))).
 { eapply transitive;[apply reflects;exact (field_bound G _ _
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A] 0 NA)|exact (source_normal_cover G H HM)]. }
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S TA) as PTA;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in PTA.
 pose proof (renaming _ _ Datatypes.S NA) as PNA;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PNA.
 pose proof (renaming _ _ Datatypes.S TU) as PTU;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in PTU.
 pose proof (renaming _ _ Datatypes.S NU) as PNU;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PNU.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR.
 pose proof (renaming _ _ Datatypes.S BW) as PBW;cbn [rename_formula] in PBW.
 eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G
  (ArithmeticIdentityReplaceSetup.normal_bound (identity H)) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))
  (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)) (ArithmeticIdentityReplaceSetup.syntax_table (identity H))
  (ArithmeticIdentityReplaceSetup.source_table (identity H))
  n (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM))
  (ArithmeticIdentityReplaceSetup.source_model G (identity H) (identity_model G H HM))
  (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM))
  (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM)) BN)|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;[eapply and_left;eapply and_right;apply here|].
 eapply (ArithmeticTypedSingleConstruction.construct _ (rename_parameters Datatypes.S H)
  (shift_term r) (shift_term n) (shift_term D) (shift_term A) (shift_term u) (shift_term a) (shift_term av) (Var 0));
 [apply under;exact PM|apply under;exact PTA|apply under;exact PNA|apply under;exact PTU|
  apply under;exact PNU|apply under;exact PHA|apply under;exact PBR|apply under;exact PBW|
  eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticTypedSinglePackage.
Print Assumptions ArithmeticTypedSinglePackage.construct.


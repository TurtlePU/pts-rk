(** Construct beta roots in the prescribed worker and seed the existing
    depth representation, preserving the separate source-dependent bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentSetup ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax
 ArithmeticSourceDepthState ArithmeticSingleEnvironmentBounds ArithmeticBoundedBetaRoot ArithmeticIdentityLogarithmicBounds
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBetaRootResources.
Module ArithmeticBetaRootState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBetaRootResources.ArithmeticBetaRootResources.
Definition point P e k W T n u L (Z:term) E:=And (ArithmeticBoundedBetaRoot.point W T n u E)
 (ArithmeticSourceDepthState.state P (level 3 (exponent e L)) k E).
Definition certificate P e k W T n u L Z:=BEx (ArithmeticSingleEnvironmentBounds.extension (data L Z))
 (point (rename_parameters S P) (shift_term e) (shift_term k) (shift_term W) (shift_term T)
  (shift_term n) (shift_term u) (shift_term L) (shift_term Z) (Var 0)).
Lemma point_bounded P e k W T n u L Z E : bounded (point P e k W T n u L Z E).
Proof. apply bounded_and;[apply ArithmeticBoundedBetaRoot.point_bounded|apply ArithmeticSourceDepthState.state_bounded]. Qed.
Lemma certificate_bounded P e k W T n u L Z : bounded (certificate P e k W T n u L Z).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P e k W T n u L Z E f : rename_formula f (point P e k W T n u L Z E)=point
 (rename_parameters f P) (rename_term f e) (rename_term f k) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f u) (rename_term f L) (rename_term f Z) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticBoundedBetaRoot.point_rename,
 ArithmeticSourceDepthState.state_rename,level_rename,exponent_rename;reflexivity. Qed.
Lemma certificate_rename P e k W T n u L Z f : rename_formula f (certificate P e k W T n u L Z)=certificate
 (rename_parameters f P) (rename_term f e) (rename_term f k) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f u) (rename_term f L) (rename_term f Z).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;
 rewrite ?ArithmeticSingleEnvironmentBounds.extension_rename,?data_rename;reflexivity. Qed.
Lemma point_subst P e k W T n u L Z E f : subst_formula f (point P e k W T n u L Z E)=point
 (subst_parameters f P) (subst_term f e) (subst_term f k) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f u) (subst_term f L) (subst_term f Z) (subst_term f E).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticBoundedBetaRoot.point_subst,
 ArithmeticSourceDepthState.state_subst,level_subst,exponent_subst;reflexivity. Qed.
Definition introduce G P e k W T n u L Z E
 (BE:derives G (Le E (ArithmeticSingleEnvironmentBounds.extension (data L Z))))
 (HP:derives G (point P e k W T n u L Z E)) : derives G (certificate P e k W T n u L Z).
Proof.
 apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition from_witness G P e k B R W T n u L Z E
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BS:derives G (Le B (base_bound P))) (WS:derives G (Le W (source_bound P)))
 (HZ:derives G (envelope e Z))
 (BE:derives G (Le E (ArithmeticSingleEnvironmentBounds.extension (data L Z))))
 (HP:derives G (ArithmeticBoundedBetaRoot.point W T n u E)) : derives G (point P e k W T n u L Z E).
Proof.
 apply and_intro;[exact HP|].
 eapply ArithmeticSourceDepthState.seed;[exact MP| |exact (witness_envelope G e L Z E HZ BE)].
 eapply ArithmeticHereditaryCarrier.two_model_fact;[exact WS|exact BS|exact MR|
 exact (ArithmeticOffsetEnvironmentSetup.base_model G (offset_parameters P) (offset_conditions G P MP))|
 exact MW|exact (ArithmeticOffsetEnvironmentSetup.source_model G (offset_parameters P) (offset_conditions G P MP))|
 eapply and_right;exact HP].
Defined.
Definition from_root G P e k B R W T n u L Z
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BS:derives G (Le B (base_bound P))) (WS:derives G (Le W (source_bound P)))
 (HZ:derives G (envelope e Z))
 (HC:derives G (ArithmeticBoundedBetaRoot.certificate (data L Z) W T n u)) : derives G (certificate P e k W T n u L Z).
Proof.
 pose proof (renaming _ _ S MP) as PP;rewrite conditions_rename in PP.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S BS) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ S WS) as PS;cbn [rename_formula] in PS.
 pose proof (renaming _ _ S HZ) as PZ;rewrite envelope_rename in PZ.
 eapply ex_elim;[exact HC|];unfold shift_formula;rewrite certificate_rename.
 match goal with |-derives ?C _=>
 assert (BE:derives C (Le (Var 0) (ArithmeticSingleEnvironmentBounds.extension (data (shift_term L) (shift_term Z))))) by
 (eapply and_left;apply here) end.
 eapply introduce;[exact BE|].
 eapply from_witness;[relax PP|relax PR|relax PW|relax PB|relax PS|relax PZ|exact BE|eapply and_right;apply here].
Defined.
Definition construct G P e k B R W T n u L Z
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BS:derives G (Le B (base_bound P))) (WS:derives G (Le W (source_bound P)))
 (KB:derives G (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) B))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit (data L Z)) W))
 (HN:derives G (Le (Exp n) L)) (BU:derives G (Le u Z))
 (SU:derives G (fact R (Succ B) Scope [n;u])) (HZ:derives G (envelope e Z)) :
 derives G (certificate P e k W T n u L Z).
Proof. eapply from_root;[exact MP|exact MR|exact MW|exact BS|exact WS|exact HZ|
 exact (ArithmeticBoundedBetaRoot.small G B R W T n u L Z MR MW KB CW HN BU SU)]. Defined.
End ArithmeticBetaRootState.
Print Assumptions ArithmeticBetaRootState.construct.

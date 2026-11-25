(** Append an atomic argument to the constructed offset identity. Its old
    rows, non-lambda images and domain replacement are deductions, rather
    than premises of the append. Numerical and actual argument guards stay
    explicit for instantiation in the physical family. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticStandardBetaBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetSubstitutionSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticScopeCarrier ArithmeticPrefixTypingSupport
 ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedMixedTelescope ArithmeticFusedFutureZeroAppend ArithmeticFusedFutureOffsetEntries
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentWidth ArithmeticSupportedAtomicInterpretation ArithmeticJointEnvironment ArithmeticOffsetIdentityEntry ArithmeticOffsetIdentityEnvironment
 ArithmeticOffsetIdentityReplacement ArithmeticOffsetIdentityAllocation.
Module ArithmeticOffsetIdentityAppend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation wr:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation current:=ArithmeticOffsetIdentityEnvironment.current.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition controls O W L P J N m n C A d D u V:=And
 (ArithmeticSupportedAtomicInterpretation.frame P J m (Add n d) D Zero (Add n d) D)
 (And (ArithmeticFusedSpineExtension.support W N m)
 (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (K W)))
 (And (Le (ext (ArithmeticOffsetEnvironmentSetup.map_bound L) u) m)
 (And (ArithmeticFusedMixedTelescope.context O (Succ n) (ext C A))
 (And (ArithmeticHereditaryNormalSyntax.normal O n A)
 (And (ArithmeticTypingOffsetOrigin.offset P Zero d A V)
 (And (ArithmeticFusedMixedTelescope.scope (K W) (Add n d) u)
 (And (ArithmeticHereditaryNormalSyntax.normal (K W) (Add n d) u)
 (And (Not (lambda u)) (ArithmeticPrefixTypingSupport.support P m (Add n d) D Zero (Add n d) D u V)))))))))).
Lemma controls_ren O W L P J N m n C A d D u V f:rename_formula f (controls O W L P J N m n C A d D u V)=
 controls (rename_parameters f O) (wr f W) (lr f L) (pr f P) (rename_parameters f J) (rename_parameters f N)
 (rename_term f m) (rename_term f n) (rename_term f C) (rename_term f A) (rename_term f d) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold controls,ArithmeticFusedMixedTelescope.context,ArithmeticFusedMixedTelescope.scope,Not;cbn [rename_formula rename_term];
 rewrite ArithmeticSupportedAtomicInterpretation.frame_ren,ArithmeticFusedMixedTelescope.support_ren,ArithmeticScopeCarrier.scope_limit_rename,
 !ArithmeticBinaryConstructors.binary_rename,ArithmeticCheckerFacts.fact_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticCheckerFacts.fact_rename,lambda_rename,ArithmeticPrefixTypingSupport.support_rename;reflexivity. Qed.
Definition extension_bound_at G O I W L P J N m b h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (X:derives G (controls O W L P J N b n C A d D u V)):derives G (Le (ext F u) b).
Proof. eapply transitive with (t:=ext (ArithmeticOffsetEnvironmentSetup.map_bound L) u);[|getH X].
 eapply ArithmeticStandardBetaBounds.binary_monotone;[|apply reflexive].
 exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ L d E F 2 ltac:(getH H)). Defined.
Definition extension_bound := fun G O I W L P J N m h n C E t T A d D F u V H X =>
 extension_bound_at G O I W L P J N m m h n C E t T A d D F u V H X.
Definition inputs_from_environment G O I W L P Q J N m b h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (X:derives G (controls O W L Q J N b n C A d D u V))
 (ENV:derives G (ArithmeticJointEnvironment.environment O (K W) J b Zero n C (Add n d) D F))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d A V)):
 derives G (ArithmeticFusedMixedTelescope.inputs O W N J b n C (Add n d) D F A u V).
Proof.
 pose proof (and_left _ _ _ H) as C0.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero))) by (getH C0).
 assert (CX:derives G (ArithmeticFusedMixedTelescope.context O (Succ n) (ext C A))) by (getH X).
 assert (BN:derives G (Le (Succ n) m)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [Succ n;ext C A] 0 CX)|getH C0]).
 assert (BA:derives G (Le A m)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G GExtend C A)|].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [Succ n;ext C A] 1 CX)|getH C0]. }
 assert (BD:derives G (Le (Add n d) m)) by (eapply transitive with (t:=Add n h);[apply ArithmeticAdditionOrder.right_monotone;getH H|getH R]).
 assert (BE:derives G (Le (ext F u) b)).
 { eapply transitive with (t:=ext (ArithmeticOffsetEnvironmentSetup.map_bound L) u);[|getH X].
   eapply ArithmeticStandardBetaBounds.binary_monotone;[|apply reflexive].
   exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ L d E F 2 ltac:(getH H)). }
 assert (BU:derives G (Le u b)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.second_bound G GExtend F u)|exact BE]).
 pose proof (ArithmeticOffsetIdentityEnvironment.normal_value_bound _ O I W L P J m h n C E t T d D F A V H ltac:(getH X) OV) as BV0.
 assert (BV:derives G (Le V b)) by (eapply transitive;[exact BV0|exact MB]).
 pose proof (ArithmeticOffsetIdentityEnvironment.images _ O I W L P J m h n C E t T d D F H) as IM.
 pose proof (ArithmeticOffsetIdentityReplacement.at_offset _ O I W L P J m h n C E t T A d D F V H ltac:(getH X) BA OV) as RA.
 assert (TY:derives G (typing J (Add n d) D u V)) by (eapply ArithmeticSupportedAtomicInterpretation.typed;[getH X|exact BU|exact BV|getH X]).
 assert (ARG:derives G (ArithmeticFusedMixedTelescope.field (K W) J (Add n d) D u V)) by (apply and_intro;[exact TY|getH X]).
 unfold ArithmeticFusedMixedTelescope.inputs;do 15 (apply and_intro;[first [exact BE|exact BV|exact ENV|exact IM|exact CX|exact ARG|exact GB|getH X|getH C0|getH R|solve [eapply transitive with (t:=m);[first [exact BN|exact BD|getH C0]|exact MB]]]|]);exact RA.
Defined.
Definition inputs_at G O I W L P J N m b h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (X:derives G (controls O W L P J N b n C A d D u V)):
 derives G (ArithmeticFusedMixedTelescope.inputs O W N J b n C (Add n d) D F A u V).
Proof.
 assert (ENV:derives G (ArithmeticJointEnvironment.environment O (K W) J b Zero n C (Add n d) D F)).
 { eapply (ArithmeticOffsetIdentityEnvironment.joint _ O P P W J b n C d D F);[getH X|].
   apply and_intro;[eapply ArithmeticSupportedEnvironmentWidth.environment;[exact MB|exact (ArithmeticOffsetIdentityEnvironment.environment _ O I W L P J P m h n C E t T d D F H)]|
   exact (ArithmeticOffsetIdentityEnvironment.images _ O I W L P J m h n C E t T d D F H)]. }
 eapply (inputs_from_environment _ O I W L P P J N m b h n C E t T A d D F u V);
 [exact H|exact MB|exact GB|exact X|exact ENV|getH X].
Defined.
Definition inputs G O I W L P J N m h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (X:derives G (controls O W L P J N m n C A d D u V)):
 derives G (ArithmeticFusedMixedTelescope.inputs O W N J m n C (Add n d) D F A u V).
Proof. eapply (inputs_at _ O I W L P J N m m h n C E t T A d D F u V);[exact H|apply reflexive| |exact X].
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero))) by (getH (and_left _ _ _ H));getH R. Defined.
Definition target O S P W m n C A d D Z:=And
 (ArithmeticSupportedEnvironmentSyntax.environment O S P (K W) m Zero (Succ n) (ext C A) (Add n d) D Zero (Succ n) (ext C A) (Add n d) D Z)
 (ArithmeticFusedSpineImages.images (K W) (Succ n) Z).
Definition append_at G O I W L P J N S m b h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (X:derives G (controls O W L P J N b n C A d D u V)):
 derives G (target O S P W b n C A d D (ext F u)).
Proof.
 pose proof (inputs_at _ O I W L P J N m b h n C E t T A d D F u V H MB GB X) as IN.
 pose proof (ArithmeticOffsetIdentityEnvironment.environment _ O I W L P J S m h n C E t T d D F H) as EN0.
 pose proof (ArithmeticSupportedEnvironmentWidth.environment _ O S P (K W) m b Zero n C (Add n d) D Zero n C (Add n d) D F MB EN0) as EN.
 apply and_intro.
 - eapply (ArithmeticFusedFutureZeroAppend.append _ O W N J S S P b n C (Add n d) D F A u V).
   apply and_intro;[exact IN|apply and_intro;[do 2 eapply and_right;exact EN|getH X]].
 - eapply ArithmeticFusedSpineImages.append;
   [exact (ArithmeticFusedMixedTelescope.worker _ O W N J b n C (Add n d) D F A u V IN)|
   exact (ArithmeticOffsetIdentityEnvironment.images _ O I W L P J m h n C E t T d D F H)|getH X].
Defined.
Lemma target_ren O S P W m n C A d D Z f:rename_formula f (target O S P W m n C A d D Z)=
 target (rename_parameters f O) (pr f S) (pr f P) (wr f W) (rename_term f m) (rename_term f n)
 (rename_term f C) (rename_term f A) (rename_term f d) (rename_term f D) (rename_term f Z).
Proof. unfold target;cbn [rename_formula];rewrite ArithmeticSupportedEnvironmentSyntax.environment_rename,
 ArithmeticFusedSpineImages.images_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma target_sub O S P W m n C A d D Z f:subst_formula f (target O S P W m n C A d D Z)=
 target (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticWorkerConstructionSetup.subst_parameters f W) (subst_term f m) (subst_term f n) (subst_term f C) (subst_term f A) (subst_term f d) (subst_term f D) (subst_term f Z).
Proof. unfold target;cbn [subst_formula];rewrite ArithmeticSupportedEnvironmentSyntax.environment_subst,
 ArithmeticOffsetIdentityEnvironment.images_sub;reflexivity. Qed.
Definition append G O I W L P J N S m h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (X:derives G (controls O W L P J N m n C A d D u V)):
 derives G (target O S P W m n C A d D (ext F u)).
Proof. eapply (append_at _ O I W L P J N S m m h n C E t T A d D F u V);[exact H|apply reflexive| |exact X].
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero))) by (getH (and_left _ _ _ H));getH R. Defined.
Definition result O S P W m n C A d D:=BEx m
 (target (rename_parameters Datatypes.S O) (pr Datatypes.S S) (pr Datatypes.S P) (wr Datatypes.S W)
 (shift_term m) (shift_term n) (shift_term C) (shift_term A) (shift_term d) (shift_term D) (Var 0)).
Lemma result_ren O S P W m n C A d D f:rename_formula f (result O S P W m n C A d D)=
 result (rename_parameters f O) (pr f S) (pr f P) (wr f W) (rename_term f m) (rename_term f n)
 (rename_term f C) (rename_term f A) (rename_term f d) (rename_term f D).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite target_ren,parameters_shift,
 !ArithmeticTypingOffsetParameters.parameters_shift,ArithmeticWorkerConstructionSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Definition result_intro G O S P W m n C A d D Z (BZ:derives G (Le Z m))
 (H:derives G (target O S P W m n C A d D Z)):derives G (result O S P W m n C A d D).
Proof. eapply (ex_intro _ _ Z);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite target_sub,parameters_inst,
 !ArithmeticTypingOffsetParameters.parameters_inst,ArithmeticWorkerConstructionSetup.parameters_inst,!instantiate_shift_term;
 apply and_intro;[exact BZ|exact H]. Defined.
Definition from_map G O I W L P J N S m h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (X:derives G (controls O W L P J N m n C A d D u V)):
 derives G (result O S P W m n C A d D).
Proof. eapply (result_intro _ O S P W m n C A d D (ext F u));
 [exact (extension_bound _ O I W L P J N m h n C E t T A d D F u V H X)|
 exact (append _ O I W L P J N S m h n C E t T A d D F u V H X)]. Defined.
Definition from_body G O I W L P J N S m h n C E t T A d D u V
 (H:derives G (ArithmeticOffsetIdentityAllocation.body O I W L P J m h n C E t T d D))
 (X:derives G (controls O W L P J N m n C A d D u V)):
 derives G (result O S P W m n C A d D).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite controls_ren in PX.
 eapply ex_elim;[exact H|]. unfold shift_formula;rewrite result_ren.
 eapply (from_map _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J) (rename_parameters Datatypes.S N) (pr Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T) (shift_term A) (shift_term d) (shift_term D) (Var 0) (shift_term u) (shift_term V));
 [eapply and_right;apply here|apply under;exact PX].
Defined.
Definition construct G O I W L P J N S m h n C t T A d D u V
 (H:derives G (ArithmeticOffsetIdentityEnvironment.basis O I W L P J m h n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (X:derives G (controls O W L P J N m n C A d D u V)):
 derives G (result O S P W m n C A d D).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite controls_ren in PX.
 eapply ex_elim;[exact (ArithmeticOffsetIdentityAllocation.construct _ O I W L P J m h n C t T d D H BD PF)|].
 unfold shift_formula;rewrite result_ren.
 eapply (from_body _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J) (rename_parameters Datatypes.S N) (pr Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (Var 0) (shift_term t) (shift_term T) (shift_term A) (shift_term d) (shift_term D) (shift_term u) (shift_term V));
 [eapply and_right;apply here|apply under;exact PX].
Defined.
Definition from_map_at G O I W L P J N S m b h n C E t T A d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (X:derives G (controls O W L P J N b n C A d D u V)):
 derives G (result O S P W b n C A d D).
Proof. eapply (result_intro _ O S P W b n C A d D (ext F u));
 [exact (extension_bound_at _ O I W L P J N m b h n C E t T A d D F u V H X)|
 exact (append_at _ O I W L P J N S m b h n C E t T A d D F u V H MB GB X)]. Defined.
Definition from_body_at G O I W L P J N S m b h n C E t T A d D u V
 (H:derives G (ArithmeticOffsetIdentityAllocation.body O I W L P J m h n C E t T d D))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (X:derives G (controls O W L P J N b n C A d D u V)):
 derives G (result O S P W b n C A d D).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite controls_ren in PX.
 pose proof (renaming _ _ Datatypes.S MB) as PMB.
 pose proof (renaming _ _ Datatypes.S GB) as PGB.
 eapply ex_elim;[exact H|]. unfold shift_formula;rewrite result_ren.
 eapply (from_map_at _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J) (rename_parameters Datatypes.S N) (pr Datatypes.S S)
 (shift_term m) (shift_term b) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T) (shift_term A) (shift_term d) (shift_term D) (Var 0) (shift_term u) (shift_term V));
 [eapply and_right;apply here|apply under;exact PMB|apply under;exact PGB|apply under;exact PX].
Defined.
Definition construct_at G O I W L P J N S m b h n C t T A d D u V
 (H:derives G (ArithmeticOffsetIdentityEnvironment.basis O I W L P J m h n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (MB:derives G (Le m b)) (GB:derives G (Le (ArithmeticFusedMixedTelescope.get_limit b) (worker_bound (K W))))
 (X:derives G (controls O W L P J N b n C A d D u V)):
 derives G (result O S P W b n C A d D).
Proof.
 pose proof (renaming _ _ Datatypes.S X) as PX;rewrite controls_ren in PX.
 pose proof (renaming _ _ Datatypes.S MB) as PMB.
 pose proof (renaming _ _ Datatypes.S GB) as PGB.
 eapply ex_elim;[exact (ArithmeticOffsetIdentityAllocation.construct _ O I W L P J m h n C t T d D H BD PF)|].
 unfold shift_formula;rewrite result_ren.
 eapply (from_body_at _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J) (rename_parameters Datatypes.S N) (pr Datatypes.S S)
 (shift_term m) (shift_term b) (shift_term h) (shift_term n) (shift_term C) (Var 0) (shift_term t) (shift_term T) (shift_term A) (shift_term d) (shift_term D) (shift_term u) (shift_term V));
 [eapply and_right;apply here|apply under;exact PMB|apply under;exact PGB|apply under;exact PX].
Defined.
End ArithmeticOffsetIdentityAppend.
Print Assumptions ArithmeticOffsetIdentityAppend.append.
Print Assumptions ArithmeticOffsetIdentityAppend.construct.
Print Assumptions ArithmeticOffsetIdentityAppend.construct_at.

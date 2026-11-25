(** Construct both actual environments while retaining their map certificate.
    This lets clients derive additional replacements before hiding the local
    witnesses, without adding them to the recursive family. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticVariableListBounds ArithmeticFusedSmallIdentity ArithmeticElementaryIdentityExport ArithmeticFusedSpineDuplicate
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentTotality ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentCoherenceSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticOffsetIdentityEntry ArithmeticFusedFutureOffsetEntries ArithmeticOffsetIdentityEnvironment.
Module ArithmeticOffsetIdentityAllocation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ir:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation wr:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation basis:=ArithmeticOffsetIdentityEnvironment.basis.
Local Abbreviation common:=ArithmeticOffsetIdentityEnvironment.common.
Local Abbreviation current:=ArithmeticOffsetIdentityEnvironment.current.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition body O I W L P J m h n C E t T d D:=BEx (ArithmeticOffsetEnvironmentSetup.map_bound L)
 (current (rename_parameters Datatypes.S O) (ir Datatypes.S I) (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T) (shift_term d) (shift_term D) (Var 0)).
Definition result O I W L P J m h n C t T d D:=BEx (ArithmeticIdentityReplaceSetup.syntax_bound I)
 (body (rename_parameters Datatypes.S O) (ir Datatypes.S I) (wr Datatypes.S W) (lr Datatypes.S L) (pr Datatypes.S P) (rename_parameters Datatypes.S J)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (Var 0) (shift_term t) (shift_term T) (shift_term d) (shift_term D)).
Lemma body_ren O I W L P J m h n C E t T d D f:rename_formula f (body O I W L P J m h n C E t T d D)=
 body (rename_parameters f O) (ir f I) (wr f W) (lr f L) (pr f P) (rename_parameters f J)
 (rename_term f m) (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f T) (rename_term f d) (rename_term f D).
Proof. unfold body,BEx;cbn [rename_formula rename_term];rewrite ArithmeticOffsetIdentityEnvironment.current_ren,
 !parameters_shift,ArithmeticIdentityReplaceSetup.parameters_shift,ArithmeticWorkerConstructionSetup.parameters_shift,
 ArithmeticOffsetEnvironmentSetup.parameters_shift,ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Lemma result_ren O I W L P J m h n C t T d D f:rename_formula f (result O I W L P J m h n C t T d D)=
 result (rename_parameters f O) (ir f I) (wr f W) (lr f L) (pr f P) (rename_parameters f J)
 (rename_term f m) (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f t) (rename_term f T) (rename_term f d) (rename_term f D).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite body_ren,
 !parameters_shift,ArithmeticIdentityReplaceSetup.parameters_shift,ArithmeticWorkerConstructionSetup.parameters_shift,
 ArithmeticOffsetEnvironmentSetup.parameters_shift,ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Definition mapped G O I W L P J m h n C E t T d D
 (H:derives G (common O I W L P J m h n C E t T)) (BD:derives G (Le d h))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D)):derives G (body O I W L P J m h n C E t T d D).
Proof.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero))) by (getH H).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH (and_left _ _ _ R)).
 pose proof (ArithmeticOffsetIdentityEnvironment.root_scope_normal _ O I W L P J m h n C E t T H) as SC.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite ArithmeticOffsetIdentityEnvironment.common_ren in PH.
 pose proof (renaming _ _ Datatypes.S BD) as PB.
 pose proof (renaming _ _ Datatypes.S PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G L d n n E ML
 (transitive G d h (ArithmeticOffsetEnvironmentSetup.base_bound L) BD ltac:(getH R)) (and_left _ _ _ SC))|].
 unfold body;apply fresh_exists,and_intro.
 - eapply (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ (lr Datatypes.S L) (shift_term d) (shift_term E) (Var 0) 2).
   eapply and_left;eapply and_right;eapply and_right;apply here.
 -
 apply and_intro;[apply under;exact PH|apply and_intro;[apply under;exact PB|apply and_intro;[apply under;exact PP|eapply and_right;apply here]]].
Defined.
Definition construct G O I W L P J m h n C t T d D
 (H:derives G (basis O I W L P J m h n C t T)) (BD:derives G (Le d h))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D)):derives G (result O I W L P J m h n C t T d D).
Proof.
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH H).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (BS:derives G (Le (ArithmeticVariableListBounds.limit n) (ArithmeticIdentityReplaceSetup.syntax_bound I))).
 { eapply transitive with (t:=ArithmeticVariableListBounds.limit (ArithmeticIdentityReplaceSetup.normal_bound I));
 [apply ArithmeticElementaryIdentityExport.limit_monotone;getH H|exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ MI)]. }
 pose proof (renaming _ _ Datatypes.S BS) as PS.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite ArithmeticOffsetIdentityEnvironment.basis_ren in PH.
 pose proof (renaming _ _ Datatypes.S BD) as PB.
 pose proof (renaming _ _ Datatypes.S PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 eapply ex_elim;[exact (ArithmeticFusedSmallIdentity.bounded_identity G (ArithmeticIdentityReplaceSetup.syntax_bound I)
 (ArithmeticIdentityReplaceSetup.syntax_table I) (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticIdentityReplaceSetup.source_table I) n
 (ArithmeticIdentityReplaceSetup.original_model _ _ MI) (ArithmeticIdentityReplaceSetup.source_model _ _ MI) BS BS)|].
 unfold result;apply fresh_exists,and_intro.
 - eapply transitive with (t:=shift_term (ArithmeticVariableListBounds.limit n));[eapply and_left;apply here|apply under;exact PS].
 -
 eapply mapped;[eapply ArithmeticOffsetIdentityEnvironment.with_identity;[apply under;exact PH|eapply and_left;eapply and_right;apply here]|apply under;exact PB|apply under;exact PP].
Defined.
End ArithmeticOffsetIdentityAllocation.
Print Assumptions ArithmeticOffsetIdentityAllocation.construct.

(** Initialize a captured closure from the retained original subject.
    The SAME allocated identity supplies its atomic rows, both actual
    replacements and the environment envelope used by repeated append. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticIdentityReplaceSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix
 ArithmeticOffsetIdentityEntry ArithmeticOffsetIdentityEnvironment ArithmeticOffsetIdentityAllocation ArithmeticOffsetIdentityReplacement
 ArithmeticSupportedEnvironmentSyntax ArithmeticFusedSpineImages
 ArithmeticFusedFutureOffsetEntries ArithmeticFusedRankOneReplaySyntax ArithmeticFusedClosureBudget
 ArithmeticWorkerBodyRankOneResult ArithmeticFusedZeroBinderBudget ArithmeticEnvironmentLiftBudget
 ArithmeticOffsetIdentityBudget ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedClosureStart.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ir:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation wr:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation nn:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation current:=ArithmeticOffsetIdentityEnvironment.current.
Local Abbreviation target:=ArithmeticOffsetIdentityEnvironment.target.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Local Lemma val_sub m f:subst_term f (val m)=val (subst_term f m).
Proof. unfold val,ArithmeticFusedRankOneReplaySyntax.sibling,ArithmeticFusedRankOneReplaySyntax.computed;
 cbn [subst_term];rewrite ArithmeticWorkerBodyRankOneResult.code_subst;
 unfold ArithmeticFusedRankOneReplaySyntax.visible,ArithmeticFusedZeroBinderBudget.data;
 cbn [subst_term];rewrite !ArithmeticEnvironmentLiftBudget.budget_subst;reflexivity. Qed.
Definition point O S P W m n C t T d D u V F:=And (target O S P W m n C d D F)
 (And (stored (val m) n F) (And (replaced (K W) Zero (Add n d) F t u) (replaced (K W) Zero (Add n d) F T V))).
Lemma point_bounded O S P W m n C t T d D u V F:bounded (point O S P W m n C t T d D u V F).
Proof. unfold point,target,ArithmeticOffsetIdentityEnvironment.target;
 repeat first [apply ArithmeticSupportedEnvironmentSyntax.environment_bounded|apply ArithmeticFusedSpineImages.images_bounded|
 apply ArithmeticFusedClosureBudget.stored_bounded|apply replaced_bounded|apply bounded_and]. Qed.
Lemma point_ren O S P W m n C t T d D u V F f:rename_formula f (point O S P W m n C t T d D u V F)=
 point (rename_parameters f O) (pr f S) (pr f P) (wr f W)
 (rn f m) (rn f n) (rn f C) (rn f t) (rn f T) (rn f d) (rn f D) (rn f u) (rn f V) (rn f F).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticOffsetIdentityEnvironment.target_ren,
 ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren,!replaced_rename;reflexivity. Qed.
Lemma point_sub O S P W m n C t T d D u V F f:subst_formula f (point O S P W m n C t T d D u V F)=
 point (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f S)
 (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticWorkerConstructionSetup.subst_parameters f W)
 (subst_term f m) (subst_term f n) (subst_term f C) (subst_term f t) (subst_term f T)
 (subst_term f d) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f F).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticOffsetIdentityEnvironment.target_sub,
 ArithmeticFusedClosureBudget.stored_sub,val_sub,!replaced_subst;reflexivity. Qed.
Definition result O S P W m n C t T d D u V:=BEx m
 (point (rename_parameters Datatypes.S O) (pr Datatypes.S S) (pr Datatypes.S P) (wr Datatypes.S W)
 (shift_term m) (shift_term n) (shift_term C) (shift_term t) (shift_term T) (shift_term d) (shift_term D) (shift_term u) (shift_term V) (Var 0)).
Lemma result_bounded O S P W m n C t T d D u V:bounded (result O S P W m n C t T d D u V).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma result_ren O S P W m n C t T d D u V f:rename_formula f (result O S P W m n C t T d D u V)=
 result (rename_parameters f O) (pr f S) (pr f P) (wr f W)
 (rn f m) (rn f n) (rn f C) (rn f t) (rn f T) (rn f d) (rn f D) (rn f u) (rn f V).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_ren,parameters_shift,
 !ArithmeticTypingOffsetParameters.parameters_shift,ArithmeticWorkerConstructionSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Definition result_intro G O S P W m n C t T d D u V F
 (BF:derives G (Le F m)) (H:derives G (point O S P W m n C t T d D u V F)):
 derives G (result O S P W m n C t T d D u V).
Proof. eapply (ex_intro _ _ F);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite point_sub,parameters_inst,
 !ArithmeticTypingOffsetParameters.parameters_inst,ArithmeticWorkerConstructionSetup.parameters_inst,!instantiate_shift_term;
 apply and_intro;[exact BF|exact H]. Defined.
Definition from_map G O I W L P J S m h n C E t T d D F u V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (NB:derives G (Le (normal_bound O) m)) (NT:derives G (nn O n t))
 (OT:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d t u))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d T V)):
 derives G (result O S P W m n C t T d D u V).
Proof.
 pose proof (and_left _ _ _ H) as H0.
 assert (TY:derives G (typing O n C t T)) by (getH H0).
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero))) by (getH H0).
 assert (BF:derives G (Le F m)).
 { eapply transitive;[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ L d E F 2 ltac:(getH H))|getH R]. }
 assert (BT:derives G (Le t m)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [n;C;t;T] 2 TY)|exact NB]).
 assert (BV:derives G (Le T m)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [n;C;t;T] 3 TY)|exact NB]).
 eapply (result_intro _ O S P W m n C t T d D u V F);[exact BF|].
 apply and_intro;[apply and_intro|apply and_intro;[exact (ArithmeticFusedClosureBudget.start _ m n F BF)|apply and_intro]].
 - exact (ArithmeticOffsetIdentityEnvironment.environment _ O I W L P J S m h n C E t T d D F H).
 - exact (ArithmeticOffsetIdentityEnvironment.images _ O I W L P J m h n C E t T d D F H).
 - exact (ArithmeticOffsetIdentityReplacement.at_offset _ O I W L P J m h n C E t T t d D F u H NT BT OT).
 - exact (ArithmeticOffsetIdentityReplacement.at_classifier _ O I W L P J m h n C E t T d D F V H BV OV).
Defined.
Definition from_body G O I W L P J S m h n C E t T d D u V
 (H:derives G (ArithmeticOffsetIdentityAllocation.body O I W L P J m h n C E t T d D))
 (NB:derives G (Le (normal_bound O) m)) (NT:derives G (nn O n t))
 (OT:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d t u))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d T V)):
 derives G (result O S P W m n C t T d D u V).
Proof.
 pose proof (renaming _ _ Datatypes.S NB) as PB.
 pose proof (renaming _ _ Datatypes.S NT) as PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN.
 pose proof (renaming _ _ Datatypes.S OT) as PT;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PT.
 pose proof (renaming _ _ Datatypes.S OV) as PV;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PV.
 eapply ex_elim;[exact H|]. unfold shift_formula;rewrite result_ren.
 eapply (from_map _ (rename_parameters Datatypes.S O) (ir Datatypes.S I) (wr Datatypes.S W) (lr Datatypes.S L)
 (pr Datatypes.S P) (rename_parameters Datatypes.S J) (pr Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T)
 (shift_term d) (shift_term D) (Var 0) (shift_term u) (shift_term V));
 [eapply and_right;apply here|apply under;exact PB|apply under;exact PN|apply under;exact PT|apply under;exact PV].
Defined.
Definition construct G O I W L P J S m h n C t T d D u V
 (H:derives G (ArithmeticOffsetIdentityEnvironment.basis O I W L P J m h n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (NB:derives G (Le (normal_bound O) m)) (NT:derives G (nn O n t))
 (OT:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d t u))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d T V)):
 derives G (result O S P W m n C t T d D u V).
Proof.
 pose proof (renaming _ _ Datatypes.S NB) as PB.
 pose proof (renaming _ _ Datatypes.S NT) as PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN.
 pose proof (renaming _ _ Datatypes.S OT) as PT;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PT.
 pose proof (renaming _ _ Datatypes.S OV) as PV;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PV.
 eapply ex_elim;[exact (ArithmeticOffsetIdentityAllocation.construct _ O I W L P J m h n C t T d D H BD PF)|].
 unfold shift_formula;rewrite result_ren.
 eapply (from_body _ (rename_parameters Datatypes.S O) (ir Datatypes.S I) (wr Datatypes.S W) (lr Datatypes.S L)
 (pr Datatypes.S P) (rename_parameters Datatypes.S J) (pr Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (Var 0) (shift_term t) (shift_term T)
 (shift_term d) (shift_term D) (shift_term u) (shift_term V));
 [eapply and_right;apply here|apply under;exact PB|apply under;exact PN|apply under;exact PT|apply under;exact PV].
Defined.
Definition funded G O U W L P J S w credit h n C t T d D u V
 (MO:derives G (conditions O)) (F:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) w)) (TY:derives G (typing O n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (NT:derives G (nn O n t)) (OT:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d t u))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d T V)):
 derives G (result O S P W (ArithmeticFusedFutureMapChoice.visible w h) n C t T d D u V).
Proof.
 assert (NB:derives G (Le (normal_bound O) (ArithmeticFusedFutureMapChoice.visible w h))).
 { eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|].
   eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
   eapply transitive;[exact PA|apply ArithmeticOffsetIdentityBudget.width_visible]. }
 eapply (ArithmeticOffsetIdentityBudget.construct _ O U W L P J w credit h n C t T);[exact MO|exact F|exact CH|exact PA|exact TY|].
 intros H f mv I BI;rewrite result_ren,ArithmeticFusedFutureMapChoice.visible_ren.
 pose proof (mv _ PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 pose proof (mv _ NT) as PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN.
 pose proof (mv _ OT) as PT;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PT.
 pose proof (mv _ OV) as PV;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PV.
 pose proof (mv _ NB) as PB;cbn [rename_formula] in PB;rewrite ArithmeticFusedFutureMapChoice.visible_ren in PB.
 eapply (construct _ (rename_parameters f O) I (wr f W) (lr f L) (pr f P) (rename_parameters f J) (pr f S)
 (ArithmeticFusedFutureMapChoice.visible (rn f w) (rn f h)) (rn f h) (rn f n) (rn f C)
 (rn f t) (rn f T) (rn f d) (rn f D) (rn f u) (rn f V));
 [exact BI|exact (mv _ BD)|exact PP|exact PB|exact PN|exact PT|exact PV].
Defined.
End ArithmeticFusedClosureStart.
Print Assumptions ArithmeticFusedClosureStart.construct.
Print Assumptions ArithmeticFusedClosureStart.funded.

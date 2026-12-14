(** Assemble all entries of the actual offset identity. Source typing and
    lookup supply declaration normality; numerals and both offsets are
    constructed. Empty contexts use the same scope/normality proof. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations ArithmeticNormalIdentity ArithmeticNormalEnvironmentBounds
 ArithmeticVariableListBounds ArithmeticNaturalTotality ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticFusedSpineDuplicate
 ArithmeticOffsetValueBounds ArithmeticOffsetEnvironmentBounds ArithmeticAuxiliaryScope ArithmeticDigitBounds ArithmeticTypingOffsetOrigin
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypedOffsetPrefix ArithmeticFusedZeroReentry ArithmeticFusedFutureOffsetEntries ArithmeticFusedFutureOffsetNormals
 ArithmeticSupportedAtomicInterpretation ArithmeticJointEnvironment ArithmeticFusedFutureOffsetVariables ArithmeticFusedSpineImages ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticSupportedEnvironmentSyntax ArithmeticOffsetIdentityEntry ArithmeticFusedSmallIdentity ArithmeticElementaryIdentityExport ArithmeticOffsetEnvironmentTotality ArithmeticOffsetEnvironmentCoherenceSyntax.
Module ArithmeticOffsetIdentityEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Q:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation cap:=ArithmeticTypingOffsetParameters.offset_bound.
Local Abbreviation frame:=ArithmeticOffsetIdentityEntry.frame.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in getH V].
Definition fields O I W L P J m h n C t T:=
 [conditions O;ArithmeticFusedSpineDuplicate.identity_origin I (K W);ArithmeticTypingOffsetSetup.conditions P;
 ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n Zero Zero Zero Zero);ArithmeticFusedZeroReentry.reserve (K W) m;
 Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound O) (syntax_bound O))) (ArithmeticIdentityReplaceSetup.syntax_bound I);
 Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound O) (syntax_bound O)) (Add (normal_bound O) (syntax_bound O))) (ArithmeticIdentityReplaceSetup.normal_bound I);
 Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P));
 Le (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) (syntax_bound J);
 Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.base_bound L);
 Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.source_bound L);
 Le n (ArithmeticIdentityReplaceSetup.normal_bound I);typing O n C t T;
 Le (syntax_bound O) m;Le (ArithmeticOffsetEnvironmentSetup.base_bound L) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P));Le (syntax_bound O) (ArithmeticTypingOffsetParameters.scope_bound P)].
Definition basis O I W L P J m h n C t T:=fold_right And (Eq Zero Zero) (fields O I W L P J m h n C t T).
Definition common O I W L P J m h n C E t T:=fold_right And (ArithmeticIdentityReplaceSyntax.identity I n E) (fields O I W L P J m h n C t T).
Definition replace_tail G Fs A B (H:derives G (fold_right And A Fs)) (HB:derives G B):derives G (fold_right And B Fs).
Proof. induction Fs as [|F Fs IH];cbn in *;[exact HB|apply and_intro;[exact (and_left _ _ _ H)|exact (IH (and_right _ _ _ H))]]. Defined.
Definition with_identity G O I W L P J m h n C E t T
 (H:derives G (basis O I W L P J m h n C t T)) (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I n E)):
 derives G (common O I W L P J m h n C E t T).
Proof. exact (replace_tail G _ _ _ H ID). Defined.
Lemma common_ren O I W L P J m h n C E t T f:rename_formula f (common O I W L P J m h n C E t T)=
 common (rename_parameters f O) (ArithmeticIdentityReplaceSetup.rename_parameters f I)
 (ArithmeticWorkerConstructionSetup.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J)
 (rename_term f m) (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f T).
Proof. unfold common,fields,ArithmeticFusedSpineDuplicate.identity_origin;cbn [fold_right rename_formula rename_term];
 rewrite !conditions_rename,ArithmeticIdentityReplaceSetup.conditions_rename,ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticFusedFutureOffsetEntries.ready_ren,ArithmeticOffsetIdentityEntry.frame_ren,ArithmeticFusedZeroReentry.reserve_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename,ArithmeticIdentityReplaceSyntax.identity_rename,typing_rename;reflexivity. Qed.
Lemma basis_ren O I W L P J m h n C t T f:rename_formula f (basis O I W L P J m h n C t T)=
 basis (rename_parameters f O) (ArithmeticIdentityReplaceSetup.rename_parameters f I)
 (ArithmeticWorkerConstructionSetup.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J)
 (rename_term f m) (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f t) (rename_term f T).
Proof. unfold basis,fields,ArithmeticFusedSpineDuplicate.identity_origin;cbn [fold_right rename_formula rename_term];
 rewrite !conditions_rename,ArithmeticIdentityReplaceSetup.conditions_rename,ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticFusedFutureOffsetEntries.ready_ren,ArithmeticOffsetIdentityEntry.frame_ren,ArithmeticFusedZeroReentry.reserve_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename,typing_rename;reflexivity. Qed.
Definition current O I W L P J m h n C E t T d D F:=And (common O I W L P J m h n C E t T)
 (And (Le d h) (And (ArithmeticTypedOffsetPrefix.state P n C d D) (ArithmeticOffsetEnvironmentBridge.output L d n n E F))).
Lemma current_ren O I W L P J m h n C E t T d D F f:rename_formula f (current O I W L P J m h n C E t T d D F)=
 current (rename_parameters f O) (ArithmeticIdentityReplaceSetup.rename_parameters f I)
 (ArithmeticWorkerConstructionSetup.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J)
 (rename_term f m) (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f T)
 (rename_term f d) (rename_term f D) (rename_term f F).
Proof. unfold current;cbn [rename_formula];rewrite common_ren,ArithmeticTypedOffsetPrefix.state_rename,ArithmeticOffsetEnvironmentBridge.output_rename;reflexivity. Qed.
Definition row_ready G O I W L P J m h n C E t T i a A
 (H:derives G (common O I W L P J m h n C E t T)) (LK:derives G (lookup O C i A)):
 derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E i a A)).
Proof.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH H).
 unfold ArithmeticFusedFutureOffsetEntries.ready;do 9 (apply and_intro;[getH R|]);apply and_intro.
 - eapply transitive with (t:=syntax_bound O);[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [C;i;A] 2 LK)|getH H].
 - eapply transitive with (t:=syntax_bound O);[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [C;i;A] 1 LK)|getH H].
Defined.
Definition at_numeral G O I W L P J S m h n C E t T d D F i a A
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (BI:derives G (Le (Succ i) n)) (LK:derives G (lookup O C i A))
 (NI:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Natural [a;i])):
 derives G (ArithmeticOffsetIdentityEntry.output S W P m n C d D F i A).
Proof.
 pose proof (and_left _ _ _ H) as C0.
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH C0).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (MP:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (getH C0).
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ MP) as MQ.
 pose proof (row_ready G O I W L P J m h n C E t T i a A C0 LK) as R.
 assert (SS:derives G (And (ArithmeticFusedFutureOffsetEntries.Ranked.beginning false (frame W L P J m h n E i a A)) (ArithmeticOffsetIdentityEntry.scopes L n a A))).
 { eapply (ArithmeticOffsetIdentityEntry.from_source_scoped _ O I W L P J m h n C E t T i a A);
 [getH C0|exact M|exact R|getH C0|getH C0|getH C0|getH C0|getH C0|getH C0|getH C0|getH C0|getH C0|exact NI|exact BI|getH C0|exact LK]. }
 pose proof (and_left _ _ _ SS) as ST.
 eapply (ArithmeticOffsetIdentityEntry.construct _ W L P J S m h n C d D E F i a A).
 unfold ArithmeticOffsetIdentityEntry.prepared;apply and_intro;[exact MP|apply and_intro;[exact ST|apply and_intro;[getH H|apply and_intro]]].
 - eapply ArithmeticModelCarrier.original_fact;[|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|
   exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (ArithmeticTypingOffsetModels.coherence_conditions _ _ MP))|exact NI].
   eapply transitive with (t:=ArithmeticOffsetSubstitutionSetup.source_bound (Q P));[getH C0|].
   eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ MQ)].
 - apply and_intro;[exact BI|apply and_intro].
   + eapply ArithmeticModelCarrier.original_fact;[getH C0|exact (original_model _ O ltac:(getH C0))|exact (ArithmeticTypingOffsetModels.scope_original _ _ MP)|exact LK].
   + do 4 (apply and_intro;[first [getH H|getH C0|getH SS]|]).
     eapply transitive with (t:=Add n h);[apply ArithmeticAdditionOrder.right_monotone;getH H|getH R].
Defined.
Definition entry G O I W L P J S m h n C E t T d D F i A
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (BI:derives G (Le (Succ i) n)) (LK:derives G (lookup O C i A)):
 derives G (ArithmeticOffsetIdentityEntry.output S W P m n C d D F i A).
Proof.
 pose proof (and_left _ _ _ H) as C0.
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH C0).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite current_ren in PH.
 pose proof (renaming _ _ Datatypes.S BI) as PB.
 pose proof (renaming _ _ Datatypes.S LK) as PL;rewrite lookup_rename in PL.
 eapply ex_elim;[eapply (ArithmeticNaturalTotality.natural_total G (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticIdentityReplaceSetup.syntax_table I) i);
 [exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|eapply transitive;[eapply ArithmeticVariableListBounds.numeric_capacity;eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact BI|getH C0]|exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ MI)]]|].
 unfold shift_formula;rewrite ArithmeticOffsetIdentityEntry.output_ren.
 eapply (at_numeral _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W) (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S J) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T) (shift_term d) (shift_term D) (shift_term F)
 (shift_term i) (Var 0) (shift_term A));[apply under;exact PH|apply under;exact PB|apply under;exact PL|eapply and_right;eapply and_right;apply here].
Defined.
Definition entries G O I W L P J S m h n C E t T d D F
 (H:derives G (current O I W L P J m h n C E t T d D F)):
 derives G (ArithmeticSupportedEnvironmentSyntax.entries O S P (K W) m Zero n C (Add n d) D Zero n C (Add n d) D F).
Proof.
 pose proof (push 2 (syntax_bound O) G _ H) as PH;unfold raise in PH;rewrite current_ren in PH.
 apply introduce,imp_intro,imp_intro.
 eapply (entry _ (up_parameters 2 O) (ArithmeticIdentityReplaceSetup.up_parameters 2 I)
 (ArithmeticWorkerConstructionSetup.up_parameters 2 W) (ArithmeticOffsetEnvironmentSetup.up_parameters 2 L)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (up_parameters 2 J) (ArithmeticTypingOffsetParameters.up_parameters 2 S)
 (up 2 m) (up 2 h) (up 2 n) (up 2 C) (up 2 E) (up 2 t) (up 2 T) (up 2 d) (up 2 D) (up 2 F)
 (Var 1) (Var 0));[apply under,under;exact PH|apply under,here|apply here].
Defined.
Definition root_scope_normal G O I W L P J m h n C E t T
 (H:derives G (common O I W L P J m h n C E t T)):
 derives G (And (ArithmeticOffsetEnvironmentSyntax.source_scoped L n n E) (ArithmeticHereditaryNormalSyntax.environment (K W) n E)).
Proof.
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH H).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (MK:derives G (conditions (K W))) by (getH (and_right _ _ _ M)).
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH H).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH (and_left _ _ _ R)).
 assert (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I n E)) by (getH H).
 pose proof (ArithmeticIdentityReplaceOperations.scoped_identity _ I n E MI ltac:(getH H) ID) as SE.
 apply and_intro.
 - eapply (ArithmeticHereditaryCarrier.two_model_fact G (ArithmeticIdentityReplaceSetup.syntax_bound I)
   (ArithmeticOffsetEnvironmentSetup.source_bound L) (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.base_bound L)
   (ArithmeticIdentityReplaceSetup.syntax_table I) (ArithmeticOffsetEnvironmentSetup.base_table L)
   (ArithmeticIdentityReplaceSetup.source_table I) (ArithmeticOffsetEnvironmentSetup.source_table L) ArithmeticHereditaryProgram.EnvScope [n;n;E]);
   [getH H|getH H|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|exact (ArithmeticIdentityReplaceSetup.source_model _ _ MI)|exact (ArithmeticOffsetEnvironmentSetup.source_model _ _ ML)|exact SE].
 - eapply ArithmeticNormalIdentity.identity_normal;[exact (original_model _ _ MK)|exact (normal_model _ _ MK)|exact (entry_model _ _ MK)|exact (worker_model _ _ MK)| |].
   + apply and_intro;[eapply and_left;exact (capacities _ _ MK)|].
     eapply ArithmeticNormalEnvironmentBounds.lower;[exact (capacities _ _ MK)|apply ArithmeticAdditionCancellation.extend_right].
   + eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K W) ArithmeticHereditaryProgram.Identity);[exact M|exact (ArithmeticIdentityReplaceOperations.source_fact _ _ _ _ MI ID)].
Defined.
Definition environment G O I W L P J S m h n C E t T d D F
 (H:derives G (current O I W L P J m h n C E t T d D F)):
 derives G (ArithmeticSupportedEnvironmentSyntax.environment O S P (K W) m Zero n C (Add n d) D Zero n C (Add n d) D F).
Proof.
 pose proof (and_left _ _ _ H) as C0.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH C0).
 pose proof (root_scope_normal _ O I W L P J m h n C E t T C0) as SC.
 assert (B:derives G (ArithmeticFusedFutureOffsetNormals.start (frame W L P J m h n E Zero Zero Zero))) by
 (unfold ArithmeticFusedFutureOffsetNormals.start;do 3 (apply and_intro;[first [getH R|getH SC]|]);getH SC).
 pose proof (ArithmeticFusedFutureOffsetNormals.at_depth _ _ d F B ltac:(getH H) ltac:(getH H)) as NS.
 apply and_intro;[exact (and_left _ _ _ NS)|apply and_intro;[exact (and_right _ _ _ NS)|]].
 exact (entries G O I W L P J S m h n C E t T d D F H).
Defined.
Definition normal_value_bound G O I W L P J m h n C E t T d D F A V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal O n A))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d A V)):derives G (Le V m).
Proof.
 pose proof (and_left _ _ _ H) as C0.
 assert (MO:derives G (conditions O)) by (getH C0).
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH C0).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH (and_left _ _ _ R)).
 assert (MQ:derives G (ArithmeticOffsetSubstitutionSetup.conditions (Q P))) by (getH R).
 pose (B:=Add (normal_bound O) (syntax_bound O)).
 assert (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.base_bound L))) by (getH C0).
 assert (CS:derives G (Le (syntax_bound O) (ArithmeticOffsetEnvironmentSetup.base_bound L))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
   eapply transitive with (t:=ArithmeticIdentityReplaceSetup.syntax_bound I);[apply ArithmeticScopeCarrier.carrier_bound;getH C0|exact CB]. }
 assert (SA:derives G (fact (ArithmeticOffsetEnvironmentSetup.base_table L) (Succ (ArithmeticOffsetEnvironmentSetup.base_bound L)) Scope [n;A])).
 { eapply (ArithmeticAuxiliaryScope.normal_scope G true);[exact CS|exact (original_model _ _ MO)|
   exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|exact (normal_model _ _ MO)|exact NA|].
   eapply ArithmeticScopeCarrier.head_bound with (B:=B).
   - eapply transitive;[getH C0|exact CB].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;A] 0 NA)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;A] 1 NA)|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply transitive with (t:=ArithmeticOffsetShiftEnvelopes.limit (ArithmeticOffsetEnvironmentSetup.base_bound L)).
 - eapply (ArithmeticOffsetValueBounds.bound _ _ _ (Q P) d n Zero A V).
   unfold ArithmeticOffsetValueBounds.frame;apply and_intro;[exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|].
   apply and_intro;[exact MQ|apply and_intro;[getH C0|apply and_intro]].
   + eapply transitive;[getH H|getH R].
   + apply and_intro;[apply zero|apply and_intro;assumption].
 - eapply transitive;[apply ArithmeticOffsetValueBounds.map_limit|].
   eapply transitive;[exact (ArithmeticOffsetEnvironmentSetup.map_cover _ _ ML)|getH R].
Defined.
Definition images G O I W L P J m h n C E t T d D F
 (H:derives G (current O I W L P J m h n C E t T d D F)):
 derives G (ArithmeticFusedSpineImages.images (K W) n F).
Proof.
 pose proof (and_left _ _ _ H) as C0.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH C0).
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH C0).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 pose proof (root_scope_normal _ O I W L P J m h n C E t T C0) as SC.
 eapply (ArithmeticFusedFutureOffsetVariables.construct _ (frame W L P J m h n E Zero Zero Zero) d F);[|getH H|getH H].
 unfold ArithmeticFusedFutureOffsetVariables.seed;do 3 (apply and_intro;[first [getH R|getH SC]|]).
 eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K W) ArithmeticHereditaryProgram.Identity);[exact M|].
 exact (ArithmeticIdentityReplaceOperations.source_fact _ _ _ _ MI ltac:(getH C0)).
Defined.
Definition target O S P W m n C d D F:=And
 (ArithmeticSupportedEnvironmentSyntax.environment O S P (K W) m Zero n C (Add n d) D Zero n C (Add n d) D F)
 (ArithmeticFusedSpineImages.images (K W) n F).
Lemma images_sub K0 k E f:subst_formula f (ArithmeticFusedSpineImages.images K0 k E)=
 ArithmeticFusedSpineImages.images (subst_parameters f K0) (subst_term f k) (subst_term f E).
Proof. unfold ArithmeticFusedSpineImages.images;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticFusedSpineImages.point_sub,
 up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition joint G O S P W J m n C d D F
 (HF:derives G (ArithmeticSupportedAtomicInterpretation.frame P J m (Add n d) D Zero (Add n d) D))
 (H:derives G (target O S P W m n C d D F)):
 derives G (ArithmeticJointEnvironment.environment O (K W) J m Zero n C (Add n d) D F).
Proof. eapply ArithmeticSupportedAtomicInterpretation.environment;
 [exact HF|exact (and_right _ _ _ H)|exact (and_left _ _ _ H)]. Defined.
Lemma target_ren O S P W m n C d D F f:rename_formula f (target O S P W m n C d D F)=
 target (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (ArithmeticWorkerConstructionSetup.rename_parameters f W) (rename_term f m) (rename_term f n) (rename_term f C) (rename_term f d) (rename_term f D) (rename_term f F).
Proof. unfold target;cbn [rename_formula];rewrite ArithmeticSupportedEnvironmentSyntax.environment_rename,ArithmeticFusedSpineImages.images_ren;reflexivity. Qed.
Lemma target_sub O S P W m n C d D F f:subst_formula f (target O S P W m n C d D F)=
 target (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticWorkerConstructionSetup.subst_parameters f W) (subst_term f m) (subst_term f n) (subst_term f C) (subst_term f d) (subst_term f D) (subst_term f F).
Proof. unfold target;cbn [subst_formula];rewrite ArithmeticSupportedEnvironmentSyntax.environment_subst,images_sub;reflexivity. Qed.
Definition result O S P W m n C d D:=BEx m
 (target (rename_parameters Datatypes.S O) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W)
 (shift_term m) (shift_term n) (shift_term C) (shift_term d) (shift_term D) (Var 0)).
Lemma result_ren O S P W m n C d D f:rename_formula f (result O S P W m n C d D)=
 result (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (ArithmeticWorkerConstructionSetup.rename_parameters f W) (rename_term f m) (rename_term f n) (rename_term f C) (rename_term f d) (rename_term f D).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite target_ren,parameters_shift,
 !ArithmeticTypingOffsetParameters.parameters_shift,ArithmeticWorkerConstructionSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Definition result_intro G O S P W m n C d D F (B:derives G (Le F m)) (H:derives G (target O S P W m n C d D F)):
 derives G (result O S P W m n C d D).
Proof. eapply (ex_intro _ _ F);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite target_sub,parameters_inst,
 !ArithmeticTypingOffsetParameters.parameters_inst,ArithmeticWorkerConstructionSetup.parameters_inst,!instantiate_shift_term;
 apply and_intro;[exact B|exact H]. Defined.
Definition with_map G O I W L P J S m h n C E t T d D F
 (H:derives G (common O I W L P J m h n C E t T)) (BD:derives G (Le d h))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D)) (MAP:derives G (ArithmeticOffsetEnvironmentBridge.output L d n n E F)):
 derives G (result O S P W m n C d D).
Proof.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH H).
 eapply (result_intro _ O S P W m n C d D F).
 - eapply transitive with (t:=ArithmeticOffsetEnvironmentSetup.map_bound L);
   [exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ L d E F 2 ltac:(getH MAP))|getH R].
 - pose proof (and_intro _ _ _ H (and_intro _ _ _ BD (and_intro _ _ _ PF MAP))) as CUR.
   apply and_intro;[exact (environment G O I W L P J S m h n C E t T d D F CUR)|
   exact (images G O I W L P J m h n C E t T d D F CUR)].
Defined.
Definition mapped G O I W L P J S m h n C E t T d D
 (H:derives G (common O I W L P J m h n C E t T)) (BD:derives G (Le d h))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D)):derives G (result O S P W m n C d D).
Proof.
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E Zero Zero Zero))) by (getH H).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH (and_left _ _ _ R)).
 pose proof (root_scope_normal _ O I W L P J m h n C E t T H) as SC.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite common_ren in PH.
 pose proof (renaming _ _ Datatypes.S BD) as PB.
 pose proof (renaming _ _ Datatypes.S PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G L d n n E ML
 (transitive G d h (ArithmeticOffsetEnvironmentSetup.base_bound L) BD ltac:(getH R)) (and_left _ _ _ SC))|].
 unfold shift_formula;rewrite result_ren.
 eapply (with_map _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W) (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S J) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term E) (shift_term t) (shift_term T) (shift_term d) (shift_term D) (Var 0));
 [apply under;exact PH|apply under;exact PB|apply under;exact PP|eapply and_right;apply here].
Defined.
Definition construct G O I W L P J S m h n C t T d D
 (H:derives G (basis O I W L P J m h n C t T)) (BD:derives G (Le d h))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D)):derives G (result O S P W m n C d D).
Proof.
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH H).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (BS:derives G (Le (ArithmeticVariableListBounds.limit n) (ArithmeticIdentityReplaceSetup.syntax_bound I))).
 { eapply transitive with (t:=ArithmeticVariableListBounds.limit (ArithmeticIdentityReplaceSetup.normal_bound I));
   [apply ArithmeticElementaryIdentityExport.limit_monotone;getH H|exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ MI)]. }
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite basis_ren in PH.
 pose proof (renaming _ _ Datatypes.S BD) as PB.
 pose proof (renaming _ _ Datatypes.S PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 eapply ex_elim;[exact (ArithmeticFusedSmallIdentity.bounded_identity G (ArithmeticIdentityReplaceSetup.syntax_bound I)
 (ArithmeticIdentityReplaceSetup.syntax_table I) (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticIdentityReplaceSetup.source_table I) n
 (ArithmeticIdentityReplaceSetup.original_model _ _ MI) (ArithmeticIdentityReplaceSetup.source_model _ _ MI) BS BS)|].
 unfold shift_formula;rewrite result_ren.
 eapply (mapped _ (rename_parameters Datatypes.S O) (ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I)
 (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W) (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S J) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (Var 0) (shift_term t) (shift_term T) (shift_term d) (shift_term D));
 [eapply with_identity;[apply under;exact PH|eapply and_left;eapply and_right;apply here]|apply under;exact PB|apply under;exact PP].
Defined.
End ArithmeticOffsetIdentityEnvironment.
Print Assumptions ArithmeticOffsetIdentityEnvironment.entry.
Print Assumptions ArithmeticOffsetIdentityEnvironment.environment.
Print Assumptions ArithmeticOffsetIdentityEnvironment.images.
Print Assumptions ArithmeticOffsetIdentityEnvironment.joint.
Print Assumptions ArithmeticOffsetIdentityEnvironment.construct.

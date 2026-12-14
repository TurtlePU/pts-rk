(** Actual zero-rank identity entries, transported by the shared offset
    induction and installed in the supported environment at the current
    context. The identity supplies both lookup and classifier replacement. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations ArithmeticIdentityReplacementTotality
 ArithmeticNormalIdentity ArithmeticNormalEnvironmentBounds ArithmeticFusedSpineDuplicate ArithmeticTypedLiftFresh
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix
 ArithmeticOffsetValueBounds ArithmeticOffsetShiftEnvelopes ArithmeticOffsetEnvironmentBounds ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticFusedZeroReentry ArithmeticFusedFutureOffsetEntries
 ArithmeticSupportedEnvironmentSyntax ArithmeticOffsetIdentitySupport ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedSingleLookupNormal ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticAuxiliaryScope ArithmeticEnvironmentScopeLookup ArithmeticEnvironmentScopeSyntax ArithmeticHereditaryCarrier ArithmeticModelCarrier ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticFusedRankOneReplaySyntax.
Module ArithmeticOffsetIdentityEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Q:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation cap:=ArithmeticTypingOffsetParameters.offset_bound.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation normalenv:=ArithmeticHereditaryNormalSyntax.environment.
Definition frame W L P J m h n E i a A:=ArithmeticFusedFutureOffsetEntries.Frame W L (Q P) J m h n n E i A (unary TVar a) A.
Local Abbreviation start W L P J m h n E i a A:=(ArithmeticFusedFutureOffsetEntries.Ranked.beginning false (frame W L P J m h n E i a A)).
Definition scopes L n a A:=And
 (fact (ArithmeticOffsetEnvironmentSetup.base_table L) (Succ (ArithmeticOffsetEnvironmentSetup.base_bound L)) Scope [n;unary TVar a])
 (fact (ArithmeticOffsetEnvironmentSetup.base_table L) (Succ (ArithmeticOffsetEnvironmentSetup.base_bound L)) Scope [n;A]).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let D:=constr:(and_right _ _ _ H) in getH D].
Definition from_identity G I W L P J m h n E i a A
 (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W)))
 (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E i a A)))
 (Z:derives G (ArithmeticFusedZeroReentry.reserve (K W) m))
 (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (NI:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Natural [a;i]))
 (BI:derives G (Le (Succ i) n)) (NA:derives G (ArithmeticIdentityReplaceSyntax.normal true I n A))
 (SE:derives G (ArithmeticOffsetEnvironmentSyntax.source_scoped L n n E))
 (SU:derives G (sc P n (unary TVar a))) (SA:derives G (sc P n A))
 (JA:derives G (fact (syntax_table J) (Succ (syntax_bound J)) Scope [n;A])):
 derives G (start W L P J m h n E i a A).
Proof.
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (MK:derives G (conditions (K W))) by (getH (and_right _ _ _ M)).
 assert (NE:derives G (normalenv (K W) n E)).
 { eapply ArithmeticNormalIdentity.identity_normal;[exact (original_model _ _ MK)|exact (normal_model _ _ MK)|exact (entry_model _ _ MK)|exact (worker_model _ _ MK)| |].
   - apply and_intro;[eapply and_left;exact (capacities _ _ MK)|].
     eapply ArithmeticNormalEnvironmentBounds.lower;[exact (capacities _ _ MK)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K W) ArithmeticHereditaryProgram.Identity);[exact M|exact (ArithmeticIdentityReplaceOperations.source_fact _ _ _ _ MI ID)]. }
 unfold ArithmeticFusedFutureOffsetEntries.Ranked.beginning;apply and_intro;[apply and_intro;[exact R|exact Z]|].
 do 4 (apply and_intro;[first [exact SE|exact SU|exact SA|exact JA]|]);apply and_intro;[exact NE|apply and_intro].
 - eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K W) ArithmeticHereditaryProgram.EnvGet);[exact M|].
   exact (ArithmeticIdentityReplaceOperations.lookup _ I n E i a MI BN ID NI BI).
 - eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K W) ArithmeticHereditaryProgram.Replace);[exact M|].
   exact (ArithmeticIdentityReplacementTotality.replace_identity _ true I Zero n E A MI (zero _ _) NA ID).
Defined.
(** Build the initial scopes and declaration normality from an original
    typing and lookup. Only actual model and numerical coverage guards remain. *)
Definition from_source_scoped G O I W L P J m h n C E t T i a A
 (MO:derives G (conditions O)) (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W)))
 (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (frame W L P J m h n E i a A)))
 (Z:derives G (ArithmeticFusedZeroReentry.reserve (K W) m))
 (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound O) (syntax_bound O))) (ArithmeticIdentityReplaceSetup.syntax_bound I)))
 (CN:derives G (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound O) (syntax_bound O)) (Add (normal_bound O) (syntax_bound O))) (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (CQ:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))))
 (CJ:derives G (Le (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) (syntax_bound J)))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.base_bound L)))
 (CW:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.source_bound L)))
 (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (ID:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (NI:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Natural [a;i]))
 (BI:derives G (Le (Succ i) n)) (TY:derives G (typing O n C t T)) (LK:derives G (lookup O C i A)):
 derives G (And (start W L P J m h n E i a A) (scopes L n a A)).
Proof.
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH (and_left _ _ _ R)).
 assert (MQ:derives G (ArithmeticOffsetSubstitutionSetup.conditions (Q P))) by (getH R).
 assert (RJ:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (getH (and_left _ _ _ R)).
 assert (MJ:derives G (conditions J)) by (getH RJ).
 pose proof (ArithmeticTypedSingleLookupNormal.construct G O I (syntax_bound O) (syntax_table O) (normal_table O) n C t T i A
 MO MI (original_model _ _ MO) (normal_model _ _ MO) (reflexive _ _) CS CN TY LK) as NA.
 pose proof (ArithmeticIdentityReplaceOperations.scoped_identity _ I n E MI BN ID) as SE.
 pose proof (ArithmeticIdentityReplaceOperations.lookup _ I n E i a MI BN ID NI BI) as GU.
 pose proof (ArithmeticEnvironmentScopeLookup.lookup_scoped G (ArithmeticIdentityReplaceSetup.worker_bound I)
 (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I))
 (ArithmeticIdentityReplaceSetup.worker_table I) E n n i (unary TVar a)
 (ArithmeticIdentityReplaceSetup.worker_model _ _ MI)
 (ArithmeticIdentityReplaceOperations.source_fact _ _ _ _ MI SE) GU) as UV.
 assert (SA:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Scope [n;A])).
 { eapply (ArithmeticAuxiliaryScope.normal_scope G true);[apply reflexive|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticIdentityReplaceSetup.normal_model _ _ MI)|exact NA|].
   eapply ArithmeticScopeCarrier.head_bound;[exact CS| |].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [n;C;t;T] 0 TY)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [C;i;A] 2 LK)|apply ArithmeticDigitBounds.extend_left]. }
 assert (QA:derives G (sc P n A)) by
 (eapply ArithmeticModelCarrier.original_fact;[exact CQ|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ MQ)|exact SA]).
 apply and_intro.
 { eapply (from_identity _ I W L P J m h n E i a A);[exact M|exact R|exact Z|exact BN|exact ID|exact NI|exact BI|exact NA| | |exact QA|].
 - eapply ArithmeticHereditaryCarrier.two_model_fact;[exact CW|exact CB|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|exact (ArithmeticIdentityReplaceSetup.source_model _ _ MI)|exact (ArithmeticOffsetEnvironmentSetup.source_model _ _ ML)|exact SE].
 - eapply ArithmeticModelCarrier.original_fact;[exact CQ|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ MQ)|eapply and_right;exact UV].
 - eapply ArithmeticModelCarrier.original_fact;[exact CJ|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ MQ)|exact (original_model _ _ MJ)|exact QA].
 }
 unfold scopes;apply and_intro;
 eapply ArithmeticModelCarrier.original_fact;
 [exact CB|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|eapply and_right;exact UV|
 exact CB|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|exact SA].
Defined.
Definition from_source := fun G O I W L P J m h n C E t T i a A MO M R Z CS CN CQ CJ CB CW BN ID NI BI TY LK =>
 and_left _ _ _ (from_source_scoped G O I W L P J m h n C E t T i a A MO M R Z CS CN CQ CJ CB CW BN ID NI BI TY LK).
Definition at_offsets G W L P J S m h n C d D E F i a A u V
 (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) (H:derives G (start W L P J m h n E i a A))
 (BD:derives G (Le d h))
 (NI:derives G (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (Q P)) (Succ (cap P)) Natural [a;i]))
 (BI:derives G (Le (Succ i) n))
 (LK:derives G (fact (ArithmeticTypingOffsetParameters.scope_table P) (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) Lookup [C;i;A]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (MAP:derives G (ArithmeticOffsetEnvironmentBridge.output L d n n E F))
 (OU:derives G (off P Zero d (unary TVar a) u)) (OV:derives G (off P Zero d A V))
 (CS:derives G (scopes L n a A))
 (CB:derives G (Le (ArithmeticOffsetEnvironmentSetup.base_bound L) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)))) (ND:derives G (Le (Add n d) m)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness S P (K W) m Zero n C (Add n d) D Zero (Add n d) D F i A).
Proof.
 pose (f:=frame W L P J m h n E i a A).
 pose proof (ArithmeticFusedFutureOffsetEntries.Ranked.at_depth false G f d F u V H BD
   (and_intro _ _ _ MAP (and_intro _ _ _ OU OV))) as OUT.
 pose proof (ArithmeticFusedFutureOffsetEntries.Ranked.base_ready false G f (and_left _ _ _ H)) as R.
 assert (DD:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)))) by
 (eapply transitive;[exact BD|getH R]).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH (and_left _ _ _ R)).
 assert (CL:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit (ArithmeticOffsetEnvironmentSetup.base_bound L)) m)).
 { eapply transitive;[apply ArithmeticOffsetValueBounds.map_limit|].
   eapply transitive with (t:=ArithmeticOffsetEnvironmentSetup.map_bound L);[getH ML|getH R]. }
 assert (BD0:derives G (Le d (ArithmeticOffsetEnvironmentSetup.base_bound L))) by (eapply transitive;[exact BD|getH R]).
 assert (BU:derives G (Le u m)).
 { eapply transitive;[eapply (ArithmeticOffsetValueBounds.bound _ _ _ (Q P) d n Zero (unary TVar a) u)|exact CL].
   unfold ArithmeticOffsetValueBounds.frame;repeat first [exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|
   exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|exact CB|exact BD0|apply zero|getH CS|exact OU|apply and_intro]. }
 assert (BV:derives G (Le V m)).
 { eapply transitive;[eapply (ArithmeticOffsetValueBounds.bound _ _ _ (Q P) d n Zero A V)|exact CL].
   unfold ArithmeticOffsetValueBounds.frame;repeat first [exact (ArithmeticOffsetEnvironmentSetup.base_model _ _ ML)|
   exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ M)|exact CB|exact BD0|apply zero|getH CS|exact OV|apply and_intro]. }
 eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro _ S P (K W) m Zero n C (Add n d) D Zero (Add n d) D F i A u V);[exact BU|exact BV|].
 apply and_intro;[getH OUT|apply and_intro;[getH OUT|apply and_intro]].
 - exact (ArithmeticOffsetIdentitySupport.rebase _ P m n C d D a i A u V (Add n d) D Zero M DD NI BI LK PF OU OV BU ND).
 - apply imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedLiftFresh.variable_not_lambda|].
   eapply imp_elim;[apply under;getH OUT|apply here].
Defined.
Lemma frame_ren W L P J m h n E i a A f:
 ArithmeticFusedFutureOffsetEntries.ren f (frame W L P J m h n E i a A)=
 frame (ArithmeticWorkerConstructionSetup.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J) (rename_term f m) (rename_term f h)
 (rename_term f n) (rename_term f E) (rename_term f i) (rename_term f a) (rename_term f A).
Proof. reflexivity. Qed.
Definition prepared W L P J m h n C d D E F i a A:=And (ArithmeticTypingOffsetSetup.conditions P)
 (And (start W L P J m h n E i a A) (And (Le d h)
 (And (fact (ArithmeticOffsetSubstitutionSetup.offset_syntax (Q P)) (Succ (cap P)) Natural [a;i])
 (And (Le (Succ i) n)
 (And (fact (ArithmeticTypingOffsetParameters.scope_table P) (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) Lookup [C;i;A])
 (And (ArithmeticTypedOffsetPrefix.state P n C d D) (And (ArithmeticOffsetEnvironmentBridge.output L d n n E F)
 (And (scopes L n a A) (And (Le (ArithmeticOffsetEnvironmentSetup.base_bound L) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))) (Le (Add n d) m)))))))))).
Lemma prepared_ren W L P J m h n C d D E F i a A f:rename_formula f (prepared W L P J m h n C d D E F i a A)=
 prepared (ArithmeticWorkerConstructionSetup.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J) (rename_term f m) (rename_term f h)
 (rename_term f n) (rename_term f C) (rename_term f d) (rename_term f D) (rename_term f E) (rename_term f F)
 (rename_term f i) (rename_term f a) (rename_term f A).
Proof. unfold prepared,scopes;cbn [rename_formula rename_term];rewrite ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticFusedFutureOffsetEntries.Ranked.beginning_ren,frame_ren,!fact_rename,ArithmeticTypedOffsetPrefix.state_rename,ArithmeticOffsetEnvironmentBridge.output_rename;reflexivity. Qed.
Definition output S W P m n C d D F i A:=ArithmeticSupportedEnvironmentSyntax.witness S P (K W) m Zero n C (Add n d) D Zero (Add n d) D F i A.
Lemma output_ren S W P m n C d D F i A f:rename_formula f (output S W P m n C d D F i A)=
 output (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f m) (rename_term f n) (rename_term f C) (rename_term f d)
 (rename_term f D) (rename_term f F) (rename_term f i) (rename_term f A).
Proof. unfold output;rewrite ArithmeticSupportedEnvironmentSyntax.witness_rename;reflexivity. Qed.
Definition ready_offsets G W L P J S m h n C d D E F i a A u V
 (H:derives G (prepared W L P J m h n C d D E F i a A))
 (OU:derives G (off P Zero d (unary TVar a) u)) (OV:derives G (off P Zero d A V)):
 derives G (output S W P m n C d D F i A).
Proof. eapply (at_offsets _ W L P J S m h n C d D E F i a A u V);
 [getH H|getH H|getH H|getH H|getH H|getH H|getH H|getH H|exact OU|exact OV|getH H|getH H|getH H]. Defined.
Definition after_image G W L P J S m h n C d D E F i a A u
 (H:derives G (prepared W L P J m h n C d D E F i a A))
 (OU:derives G (off P Zero d (unary TVar a) u)):derives G (output S W P m n C d D F i A).
Proof.
 assert (B:derives G (start W L P J m h n E i a A)) by (getH H).
 pose proof (ArithmeticFusedFutureOffsetEntries.Ranked.base_ready false G _ (and_left _ _ _ B)) as R.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite prepared_ren in PH.
 pose proof (renaming _ _ Datatypes.S OU) as PU;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticArgumentPruning.unary_rename in PU.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G (Q P) n Zero d A
 (ArithmeticTypingOffsetModels.substitution_conditions _ P ltac:(getH H))
 (transitive G d h (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) ltac:(getH H) ltac:(getH R)) (zero _ _) ltac:(getH B))|].
 unfold shift_formula;rewrite output_ren.
 eapply (ready_offsets _ (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W) (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S J) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term d) (shift_term D) (shift_term E) (shift_term F)
 (shift_term i) (shift_term a) (shift_term A) (shift_term u) (Var 0));[apply under;exact PH|apply under;exact PU|eapply and_right;apply here].
Defined.
Definition construct G W L P J S m h n C d D E F i a A
 (H:derives G (prepared W L P J m h n C d D E F i a A)):derives G (output S W P m n C d D F i A).
Proof.
 assert (B:derives G (start W L P J m h n E i a A)) by (getH H).
 pose proof (ArithmeticFusedFutureOffsetEntries.Ranked.base_ready false G _ (and_left _ _ _ B)) as R.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite prepared_ren in PH.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G (Q P) n Zero d (unary TVar a)
 (ArithmeticTypingOffsetModels.substitution_conditions _ P ltac:(getH H))
 (transitive G d h (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) ltac:(getH H) ltac:(getH R)) (zero _ _) ltac:(getH B))|].
 unfold shift_formula;rewrite output_ren.
 eapply (after_image _ (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W) (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S J) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term n) (shift_term C) (shift_term d) (shift_term D) (shift_term E) (shift_term F)
 (shift_term i) (shift_term a) (shift_term A) (Var 0));[apply under;exact PH|eapply and_right;apply here].
Defined.
End ArithmeticOffsetIdentityEntry.
Print Assumptions ArithmeticOffsetIdentityEntry.from_identity.
Print Assumptions ArithmeticOffsetIdentityEntry.at_offsets.
Print Assumptions ArithmeticOffsetIdentityEntry.construct.
Print Assumptions ArithmeticOffsetIdentityEntry.from_source.

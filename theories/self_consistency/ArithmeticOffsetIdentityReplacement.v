(** Replace an arbitrary original normal term through the actual offset
    identity. In particular a lambda domain need not be a context lookup. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticAuxiliaryScope ArithmeticTypingNormality ArithmeticTypingScopes ArithmeticModelCarrier ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations ArithmeticIdentityReplacementTotality
 ArithmeticFusedSpineDuplicate ArithmeticFusedRankOneReplaySyntax ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticOffsetIdentityEntry ArithmeticOffsetIdentityEnvironment ArithmeticFusedFutureOffsetEntries ArithmeticFusedZeroReentry.
Module ArithmeticOffsetIdentityReplacement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Q:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation common:=ArithmeticOffsetIdentityEnvironment.common.
Local Abbreviation current:=ArithmeticOffsetIdentityEnvironment.current.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition frame W L P J m h n E A:=ArithmeticFusedFutureOffsetEntries.Frame W L (Q P) J m h n n E Zero A A A.
Definition prepare_scoped G O I W L P J m h n C E t T A
 (H:derives G (common O I W L P J m h n C E t T))
 (NI:derives G (ArithmeticIdentityReplaceSyntax.normal true I n A))
 (SI:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Scope [n;A]))
 (BA:derives G (Le A m)):
 derives G (ArithmeticFusedFutureOffsetEntries.Core.beginning false false (frame W L P J m h n E A)).
Proof.
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH H).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (R:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n E Zero Zero Zero))) by (getH H).
 assert (MQ:derives G (ArithmeticOffsetSubstitutionSetup.conditions (Q P))) by (getH R).
 assert (JR:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (getH (and_left _ _ _ R)).
 assert (MJ:derives G (conditions J)) by (getH JR).
 assert (SQ:derives G (ArithmeticTypingOffsetOrigin.type_scope P n A)).
 { eapply (ArithmeticModelCarrier.original_fact G (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))
   (ArithmeticIdentityReplaceSetup.syntax_table I) (ArithmeticOffsetSubstitutionSetup.source_table (Q P)) Scope [n;A]);
   [getH H|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ MQ)|exact SI]. }
 assert (SJ:derives G (fact (syntax_table J) (Succ (syntax_bound J)) Scope [n;A])).
 { eapply (ArithmeticModelCarrier.original_fact G (ArithmeticOffsetSubstitutionSetup.source_bound (Q P)) (syntax_bound J)
   (ArithmeticOffsetSubstitutionSetup.source_table (Q P)) (syntax_table J) Scope [n;A]);
   [getH H|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ MQ)|exact (original_model _ _ MJ)|exact SQ]. }
 pose proof (ArithmeticOffsetIdentityEnvironment.root_scope_normal _ O I W L P J m h n C E t T H) as SN.
 unfold ArithmeticFusedFutureOffsetEntries.Core.beginning;apply and_intro;[apply and_intro|].
 - unfold ArithmeticFusedFutureOffsetEntries.ready;do 9 (apply and_intro;[getH R|]);apply and_intro;[exact BA|apply zero].
 - getH H.
 - do 5 (apply and_intro;[first [getH SN|exact SQ|exact SJ]|]);apply and_intro;[apply eq_reflexivity|].
   eapply (ArithmeticFusedSpineDuplicate.old_fact _ I (K W) ArithmeticHereditaryProgram.Replace);[exact M|].
   exact (ArithmeticIdentityReplacementTotality.replace_identity _ true I Zero n E A MI (zero _ _) NI ltac:(getH H)).
Defined.
Definition prepare G O I W L P J m h n C E t T A
 (H:derives G (common O I W L P J m h n C E t T))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal O n A)) (BA:derives G (Le A m)):
 derives G (ArithmeticFusedFutureOffsetEntries.Core.beginning false false (frame W L P J m h n E A)).
Proof.
 assert (MO:derives G (conditions O)) by (getH H).
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH H).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 pose (B:=Add (normal_bound O) (syntax_bound O)).
 assert (BS:derives G (Le B (ArithmeticIdentityReplaceSetup.syntax_bound I))) by (apply ArithmeticScopeCarrier.carrier_bound;getH H).
 assert (CN:derives G (Le (normal_bound O) (ArithmeticIdentityReplaceSetup.normal_bound I))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive with (t:=B);[apply reflexive|].
   eapply transitive with (t:=ArithmeticNormalCallBounds.both_head B B);[|getH H].
   eapply transitive;[exact (ArithmeticCallBounds.call_field G (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [B;B] 0)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (CS:derives G (Le (syntax_bound O) (ArithmeticIdentityReplaceSetup.syntax_bound I))) by
 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact BS]).
 assert (NI:derives G (ArithmeticIdentityReplaceSyntax.normal true I n A)).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound O) (ArithmeticIdentityReplaceSetup.normal_bound I)
   (syntax_bound O) (ArithmeticIdentityReplaceSetup.syntax_bound I) (syntax_table O) (ArithmeticIdentityReplaceSetup.syntax_table I)
   (normal_table O) (ArithmeticIdentityReplaceSetup.normal_table I) ArithmeticNormalizedProgram.Normal [n;A]);
   [exact CN|exact CS|exact (original_model _ _ MO)|exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|
   exact (normal_model _ _ MO)|exact (ArithmeticIdentityReplaceSetup.normal_model _ _ MI)|exact NA]. }
 assert (SI:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Scope [n;A])).
 { eapply (ArithmeticAuxiliaryScope.normal_scope G true);[exact CS|exact (original_model _ _ MO)|
   exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|exact (normal_model _ _ MO)|exact NA|].
   eapply ArithmeticScopeCarrier.head_bound;[getH H| |];eapply transitive;
   [apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;A] 0 NA)|apply ArithmeticAdditionCancellation.extend_right|
   apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;A] 1 NA)|apply ArithmeticAdditionCancellation.extend_right]. }
 exact (prepare_scoped _ O I W L P J m h n C E t T A H NI SI BA).
Defined.
Definition from_beginning G O I W L P J m h n C E t T A d D F V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (B:derives G (ArithmeticFusedFutureOffsetEntries.Core.beginning false false (frame W L P J m h n E A)))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d A V)):
 derives G (replaced (K W) Zero (Add n d) F A V).
Proof.
 assert (OBS:derives G (ArithmeticFusedFutureOffsetEntries.Core.observed (frame W L P J m h n E A) d F V V)) by
 (apply and_intro;[getH H|apply and_intro;exact OV]).
 pose proof (ArithmeticFusedFutureOffsetEntries.Core.at_depth false false G (frame W L P J m h n E A) d F V V
 B ltac:(getH H) OBS) as R.
 getH R.
Defined.
Definition at_offset G O I W L P J m h n C E t T A d D F V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal O n A)) (BA:derives G (Le A m))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d A V)):
 derives G (replaced (K W) Zero (Add n d) F A V).
Proof.
 exact (from_beginning _ O I W L P J m h n C E t T A d D F V H
  (prepare _ O I W L P J m h n C E t T A (and_left _ _ _ H) NA BA) OV).
Defined.
(** The remembered classifier is recovered from its original typing. Its
    normality and scope are derived in the already allocated identity models. *)
Definition at_classifier G O I W L P J m h n C E t T d D F V
 (H:derives G (current O I W L P J m h n C E t T d D F))
 (BT:derives G (Le T m)) (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d T V)):
 derives G (replaced (K W) Zero (Add n d) F T V).
Proof.
 pose proof (and_left _ _ _ H) as H0.
 assert (MO:derives G (conditions O)) by (getH H0).
 assert (M:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (K W))) by (getH H0).
 assert (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) by (getH M).
 assert (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound O) (syntax_bound O))) (ArithmeticIdentityReplaceSetup.syntax_bound I))) by (getH H0).
 assert (CN:derives G (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound O) (syntax_bound O)) (Add (normal_bound O) (syntax_bound O))) (ArithmeticIdentityReplaceSetup.normal_bound I))) by (getH H0).
 assert (TY:derives G (typing O n C t T)) by (getH H0).
 pose proof (ArithmeticTypingNormality.type_normal _ (normal_bound O) (syntax_bound O)
  (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticIdentityReplaceSetup.normal_bound I)
  (syntax_table O) (ArithmeticIdentityReplaceSetup.syntax_table I) (normal_table O) (ArithmeticIdentityReplaceSetup.normal_table I)
  n C t T CS CN (original_model _ _ MO) (ArithmeticIdentityReplaceSetup.original_model _ _ MI)
  (normal_model _ _ MO) (ArithmeticIdentityReplaceSetup.normal_model _ _ MI) TY) as NT.
 pose proof (ArithmeticTypingScopes.typing_scopes _ (normal_bound O) (syntax_bound O)
  (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticIdentityReplaceSetup.normal_bound I)
  (syntax_table O) (ArithmeticIdentityReplaceSetup.syntax_table I) (normal_table O) (ArithmeticIdentityReplaceSetup.normal_table I)
  n C t T CS CN (original_model _ _ MO) (ArithmeticIdentityReplaceSetup.original_model _ _ MI)
  (normal_model _ _ MO) (ArithmeticIdentityReplaceSetup.normal_model _ _ MI) TY) as ST.
 eapply (from_beginning _ O I W L P J m h n C E t T T d D F V);[exact H| |exact OV].
 exact (prepare_scoped _ O I W L P J m h n C E t T T H0 NT (and_right _ _ _ (and_right _ _ _ ST)) BT).
Defined.
End ArithmeticOffsetIdentityReplacement.
Print Assumptions ArithmeticOffsetIdentityReplacement.at_offset.
Print Assumptions ArithmeticOffsetIdentityReplacement.at_classifier.

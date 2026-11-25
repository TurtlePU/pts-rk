(** Fixed origin entries are initialized, advanced through actual shifts,
    and interpreted using the reused typing setup at the current amount. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOffsetShiftBridge ArithmeticOffsetShiftExtension ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetContextData ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetTypeScope ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetResults ArithmeticTypingOffset ArithmeticFixedOriginSyntax.
Module ArithmeticFixedOriginOperations.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin
 ArithmeticFixedOriginSyntax.ArithmeticFixedOriginSyntax.
Definition subject_scope G P m D t A (HP:derives G (conditions P)) (HT:derives G (origin P m D t A)) :
 derives G (type_scope P m t).
Proof. exact (scope_input_fact G P Scope [m;t] HP (ArithmeticTypingOffsetCarrier.typed_subject G P m D t A HP HT)). Defined.
Definition zero_offset G P m t (HP:derives G (conditions P)) (HT:derives G (type_scope P m t)) :
 derives G (offset P Zero Zero t t).
Proof.
 pose proof (substitution_conditions G P HP) as MS.
 exact (ArithmeticOffsetShiftBridge.zero_fact G (ArithmeticOffsetSubstitutionSetup.coherence (substitutions P))
  (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))
  (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P)) m Zero t
  (ArithmeticOffsetSubstitutionSetup.coherence_conditions G (substitutions P) MS)
  (ArithmeticOffsetSubstitutionSetup.source_model G (substitutions P) MS)
  (ArithmeticOffsetSubstitutionSetup.offset_capacity G (substitutions P) MS) (zero G m) HT).
Defined.
Definition initial G P m D t A (HP:derives G (conditions P)) (HT:derives G (origin P m D t A)) :
 derives G (entry P m D Zero t A).
Proof.
 eapply introduce;apply and_intro;[exact HT|apply and_intro].
 - exact (zero_offset G P m t HP (subject_scope G P m D t A HP HT)).
 - exact (zero_offset G P m A HP (ArithmeticTypingOffsetTypeScope.derive G P m D t A HP HT)).
Defined.
Definition advance_point G P m D d u V t A v W
 (HP:derives G (conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (point P m D d u V t A))
 (HU:derives G (shifted P Zero u v)) (HV:derives G (shifted P Zero V W)) :
 derives G (point P m D (Succ d) v W t A).
Proof.
 pose proof (and_left _ _ _ HE) as HT.
 apply and_intro;[exact HT|apply and_intro].
 - exact (ArithmeticOffsetShiftExtension.advance G (substitutions P) m Zero d t u v
   (substitution_conditions G P HP) HD (zero G m) (subject_scope G P m D t A HP HT)
   (and_left _ _ _ (and_right _ _ _ HE)) HU).
 - exact (ArithmeticOffsetShiftExtension.advance G (substitutions P) m Zero d A V W
   (substitution_conditions G P HP) HD (zero G m) (ArithmeticTypingOffsetTypeScope.derive G P m D t A HP HT)
   (and_right _ _ _ (and_right _ _ _ HE)) HV).
Defined.
Definition advance G P m D d u V v W
 (HP:derives G (conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (entry P m D d u V))
 (HU:derives G (shifted P Zero u v)) (HV:derives G (shifted P Zero V W)) :
 derives G (entry P m D (Succ d) v W).
Proof.
 pose proof (push 2 (src_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite conditions_rename in PHP.
 pose proof (push 2 (src_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula rename_term] in PHD.
 pose proof (push 2 (src_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite shifted_rename in PHU.
 pose proof (push 2 (src_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite shifted_rename in PHV.
 unfold entry in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply advance_point;[relax PHP|relax PHD|apply here|relax PHU|relax PHV].
Defined.
Definition typed_point G P m D d E u V t A I
 (HP:derives G (conditions (ArithmeticTypingOffsetReamount.at_amount P d I)))
 (HI:derives G (ArithmeticOffsetContextData.insertion I (Succ (context_bound P)) m D Zero E))
 (HE:derives G (point P m D d u V t A)) :
 derives G (ArithmeticTypingOffsetResults.result P (Add m d) E u V).
Proof.
 exact (ArithmeticTypingOffset.typing_transport G (ArithmeticTypingOffsetReamount.at_amount P d I)
 m D t A Zero E u V HP (and_left _ _ _ HE) HI
 (and_left _ _ _ (and_right _ _ _ HE)) (and_right _ _ _ (and_right _ _ _ HE))).
Defined.
Definition typed G P m D d E u V I
 (HP:derives G (conditions (ArithmeticTypingOffsetReamount.at_amount P d I)))
 (HI:derives G (ArithmeticOffsetContextData.insertion I (Succ (context_bound P)) m D Zero E))
 (HE:derives G (entry P m D d u V)) :
 derives G (ArithmeticTypingOffsetResults.result P (Add m d) E u V).
Proof.
 pose proof (push 2 (src_bound P) G _ HP) as PHP;unfold raise in PHP;
 rewrite conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename in PHP.
 pose proof (push 2 (src_bound P) G _ HI) as PHI;unfold raise in PHI;
 rewrite ArithmeticOffsetContextData.insertion_rename in PHI.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite ArithmeticTypingOffsetResults.result_rename;cbn [rename_term].
 eapply typed_point;[relax PHP|relax PHI|apply here].
Defined.
End ArithmeticFixedOriginOperations.
Print Assumptions ArithmeticFixedOriginOperations.initial.
Print Assumptions ArithmeticFixedOriginOperations.advance.
Print Assumptions ArithmeticFixedOriginOperations.typed.

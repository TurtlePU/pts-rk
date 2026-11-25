(** Retain a fixed source classification through arbitrarily many actual
    shifts, recording only the direct offset from the original subject. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOffsetShiftExtension ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticFixedOriginOperations ArithmeticPrefixClassifierSyntax.
Module ArithmeticPrefixClassifierOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin
 ArithmeticPrefixClassifierSyntax.ArithmeticPrefixClassifierSyntax.
Definition initial G P r m C A a av (HP:derives G (conditions P))
 (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
 (HR:derives G (Le av r)) (HT:derives G (origin P m C A (unary TSort a))) :
 derives G (entry P r m C Zero A).
Proof.
 eapply introduce;apply and_intro;[exact HN|apply and_intro;[exact HR|apply and_intro;[exact HT|]]].
 exact (ArithmeticFixedOriginOperations.zero_offset G P m A HP
  (ArithmeticFixedOriginOperations.subject_scope G P m C A (unary TSort a) HP HT)).
Defined.
Definition advance_point G P r m C d A a av B V (HP:derives G (conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (point P r m C d A a av B)) (HS:derives G (shifted P Zero A V)) :
 derives G (point P r m C (Succ d) V a av B).
Proof.
 pose proof (and_right _ _ _ HE) as HRest;pose proof (and_right _ _ _ HRest) as HOrigin.
 pose proof (and_left _ _ _ HOrigin) as HT.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;exact HRest|apply and_intro;[exact HT|]]].
 exact (ArithmeticOffsetShiftExtension.advance G (substitutions P) m Zero d B A V
  (substitution_conditions G P HP) HD (zero G m)
  (ArithmeticFixedOriginOperations.subject_scope G P m C B (unary TSort a) HP HT)
  (and_right _ _ _ HOrigin) HS).
Defined.
Definition advance G P r m C d A V (HP:derives G (conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (HE:derives G (entry P r m C d A)) (HS:derives G (shifted P Zero A V)) :
 derives G (entry P r m C (Succ d) V).
Proof.
 pose proof (push 3 (src_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite conditions_rename in PHP.
 pose proof (push 3 (src_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula rename_term] in PHD.
 pose proof (push 3 (src_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 unfold entry in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply advance_point;[relax PHP|relax PHD|apply here|relax PHS].
Defined.
End ArithmeticPrefixClassifierOperations.
Print Assumptions ArithmeticPrefixClassifierOperations.initial.
Print Assumptions ArithmeticPrefixClassifierOperations.advance.

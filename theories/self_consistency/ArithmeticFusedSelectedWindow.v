(** Place a guarded substitution in one fixed history observer. Both
    hereditary grade ceilings follow by induction on the two input stamps.
    The same copied label carries all common outer-variable grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRankedSubstitutionSupply ArithmeticOffsetSubstitutionSetup ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticStampCeilingRows ArithmeticRankedLabelCeiling ArithmeticStampCopyGuardedSource ArithmeticUniformStampSupply ArithmeticUniformContractumRows
 ArithmeticGuardedContractumCeiling ArithmeticUniformContractumSupply ArithmeticFusedSelectedCeiling
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation size:=ArithmeticStampCeilingRows.size. Local Abbreviation ceiling:=ArithmeticRankedLabelCeiling.model.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source. Local Abbreviation origins:=ArithmeticStampCopyGuardedSource.origins.
Local Abbreviation window:=ArithmeticUniformContractumRows.window. Local Abbreviation result:=ArithmeticUniformContractumSupply.result.
Definition limits G (s:fs) P B U (family:fam G s P)(body:derives G (Le (s 0) B))(arg:derives G (Le (s 22) B))
 (model:derives G (ceiling (size B) U)):derives G (ArithmeticGuardedContractumCeiling.limits s B (size B) U (size B) U).
Proof.
 apply and_intro;[exact model|apply and_intro;[|apply and_intro;[exact model|]]].
 - eapply ArithmeticFusedSelectedCeiling.from_rank;[exact (ArithmeticRankedSubstitutionSupply.body_model _ _ _ family)|
   exact (ArithmeticRankedSubstitutionSupply.body_stamp _ _ _ family)|exact model|exact body|apply reflexive].
 - eapply ArithmeticFusedSelectedCeiling.from_rank;[exact (ArithmeticRankedSubstitutionSupply.arg_model _ _ _ family)|
   exact (ArithmeticRankedSubstitutionSupply.arg_stamp _ _ _ family)|exact model|exact arg|apply reflexive].
Defined.
Theorem fresh G (p s o:fs) P Z (src:fam G s P)(O:derives G (origins s o))
 (body:derives G (Le (s 0)(p 0)))(arg:derives G (Le (s 22)(p 0)))
 (room:derives G (window p s))(go:result G p s o Z):derives G Z.
Proof.
 eapply (ArithmeticUniformStampSupply.ceiling G (size (p 0)));intros J f C m mc.
 pose (family:=ArithmeticRankedSubstitutionSupply.lift G s P J f m src).
 eapply (ArithmeticUniformContractumSupply.fresh J (ren f p)(ren f s)(ren f o) _ (size (rn f(p 0))) C (size (rn f(p 0))) C).
 - exact family.
 - pose proof (m _ O) as H;rewrite ArithmeticStampCopyGuardedSource.origins_ren in H;exact H.
 - exact (limits J (ren f s) _ _ C family (m _ body)(m _ arg) mc).
 - pose proof (m _ room) as H;rewrite ArithmeticUniformContractumRows.window_ren in H;exact H.
 - exact (ArithmeticUniformContractumSupply.lift_result G p s o Z J f m go).
Qed.
End ArithmeticFusedSelectedWindow.
Print Assumptions ArithmeticFusedSelectedWindow.fresh.

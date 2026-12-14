(** Interpret a stored classifier through separately chosen source tables.
    Only its original typing observer is compared. The physical prefix
    can have an arbitrarily large output or worker helper. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier
 ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticFixedOriginOperations ArithmeticOffsetSubstitutionSetup ArithmeticPrefixClassifierSyntax ArithmeticPrefixClassifierInterpretation ArithmeticFusedFutureCrossOffset ArithmeticFusedFutureSourcePrefix
 ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix.
Module ArithmeticFusedFutureSourceClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module C:=ArithmeticPrefixClassifierSyntax.ArithmeticPrefixClassifierSyntax.
Module Q:=ArithmeticFusedFutureSourcePrefix.ArithmeticFusedFutureSourcePrefix.
Module K:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation wf:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation sub:=P.substitutions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ob P0:=(ArithmeticOffsetSubstitutionSetup.source_bound (sub P0)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition ready P0 V d:=And (wf P0) (And (wf V) (And (Le (P.src_bound P0) (P.src_bound V)) (And (Le d (ob P0)) (Le d (ob V))))).
Lemma ready_ren P0 V d f:rename_formula f (ready P0 V d)=ready (P.rename_parameters f P0) (P.rename_parameters f V) (rn f d).
Proof. unfold ready;cbn [rename_formula];rewrite !ArithmeticTypingOffsetSetup.conditions_rename;reflexivity. Qed.
Definition point G P0 V r n D d A a i B (H:derives G (ready P0 V d)) (S:derives G (C.point P0 r n D d A a i B)):derives G (C.point V r n D d A a i B).
Proof.
 assert (p:derives G (wf P0)) by (field H). assert (q:derives G (wf V)) by (field H).
 assert (orig:derives G (ArithmeticTypingOffsetOrigin.origin V n D B (unary TSort a))).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (P.src_bound P0) (P.src_bound V) (P.src_bound P0) (P.src_bound V) (P.src_original P0) (P.src_original V) (P.src_aux P0) (P.src_aux V));
   [field H|field H|exact (ArithmeticTypingOffsetSetup.source_original _ _ p)|exact (ArithmeticTypingOffsetSetup.source_original _ _ q)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ p)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ q)|field S]. }
 apply and_intro;[|apply and_intro;[field S|apply and_intro;[exact orig|]]].
 - eapply (ArithmeticModelCarrier.original_fact _ (P.src_bound P0) (P.src_bound V) (P.src_original P0) (P.src_original V));[field H|exact (ArithmeticTypingOffsetSetup.source_original _ _ p)|exact (ArithmeticTypingOffsetSetup.source_original _ _ q)|field S].
 - eapply (ArithmeticFusedFutureCrossOffset.transfer _ P0 V n);[|field S].
   unfold ArithmeticFusedFutureCrossOffset.start;repeat first [exact p|exact q|field H|solve [eapply (ArithmeticFixedOriginOperations.subject_scope _ P0 n D B (unary TSort a));[exact p|field S]]|
     exact (ArithmeticFixedOriginOperations.subject_scope _ V n D B (unary TSort a) q orig)|apply and_intro].
Defined.
Definition store G P0 V r n D d A (H:derives G (ready P0 V d)) (S:derives G (C.entry P0 r n D d A)):derives G (C.entry V r n D d A).
Proof. pose (b:=P.src_bound P0);pose proof (push 3 b G _ H) as HH;unfold raise in HH;rewrite ready_ren in HH.
 eapply (eliminate 3 b);[|exact S];unfold raise;rewrite C.entry_rename;eapply C.introduce,point;[apply under;exact HH|apply here].
Defined.
Definition classify G P0 V J r n D d X A B R (H:derives G (Q.start P0 V n D d X B R))
 (cost:derives G (Le (P.src_bound P0) (P.src_bound V))) (local_wf:derives G (fact (P.src_aux V) (Succ (P.src_bound V)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [Add n d;X]))
 (observer:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (syntax:derives G (Le (P.out_bound V) (ArithmeticHereditaryNormalSetup.syntax_bound J))) (norm:derives G (Le (P.out_aux_bound V) (ArithmeticHereditaryNormalSetup.normal_bound J)))
 (budget:derives G (Le d (P.amount V))) (domain:derives G (Le X (ArithmeticFixedOriginInterpretation.seed V))) (S:derives G (C.entry P0 r n D d A)):
 derives G (ArithmeticTypedEnvironmentSyntax.classified J r (Add n d) X A).
Proof.
 eapply (ArithmeticPrefixClassifierInterpretation.classify _ V);[field H|exact observer|exact syntax|exact norm|exact budget|exact (Q.transfer _ P0 V n D d X B R H local_wf)|exact domain|].
 eapply (store _ P0 V);[unfold ready;repeat first [exact cost|field H|apply and_intro]|exact S].
Defined.
End ArithmeticFusedFutureSourceClassifier.
Print Assumptions ArithmeticFusedFutureSourceClassifier.classify.

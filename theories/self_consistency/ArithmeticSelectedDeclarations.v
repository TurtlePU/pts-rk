(** A declaration of a given grade visible through a typed prefix. A row
    names the original lookup and the actual prefix. All rows are bounded
    in the same fixed transport setup, independently of binder depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticTypedVariable ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticRankStampPrefixGrade ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSelectedDeclarations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Definition limit F:=Add (src_bound F) (amount F).
(** Slots are the original level, context, offset, index, classifier and sort code. *)
Definition fields F n E k a (s:fs):=And (Eq (Add (s 0) (s 2)) n) (And (Eq (Add (s 3) (s 2)) k)
 (And (ArithmeticTypedOffsetPrefix.state F (s 0) (s 1) (s 2) E)
 (And (fact (src_original F) (Succ (src_bound F)) Lookup [s 1;s 3;s 4])
 (And (fact (src_aux F) (Succ (src_bound F)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [s 0;s 1;s 4;unary TSort (s 5)])
 (fact (src_original F) (Succ (src_bound F)) Natural [s 5;a]))))).
Definition tracks F n E k a:=exists_block 6 (limit F) (fields (up_parameters 6 F) (up 6 n) (up 6 E) (up 6 k) (up 6 a) Var).
Lemma fields_ren F n E k a s f:rename_formula f (fields F n E k a s)=fields (rename_parameters f F) (rename_term f n) (rename_term f E) (rename_term f k) (rename_term f a) (ren f s).
Proof. unfold fields;cbn [rename_formula];rewrite ArithmeticTypedOffsetPrefix.state_rename,!fact_rename;cbn [map];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma fields_sub F n E k a s f:subst_formula f (fields F n E k a s)=fields (subst_parameters f F) (subst_term f n) (subst_term f E) (subst_term f k) (subst_term f a) (sub f s).
Proof. unfold fields;cbn [subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,!fact_subst;cbn [map];rewrite ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma tracks_ren F n E k a f:rename_formula f (tracks F n E k a)=tracks (rename_parameters f F) (rename_term f n) (rename_term f E) (rename_term f k) (rename_term f a).
Proof. unfold tracks;rewrite block_rename,fields_ren,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma tracks_sub F n E k a f:subst_formula f (tracks F n E k a)=tracks (subst_parameters f F) (subst_term f n) (subst_term f E) (subst_term f k) (subst_term f a).
Proof. unfold tracks;rewrite ArithmeticGroundHornSyntax.block_subst,fields_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma tracks_bounded F n E k a:bounded (tracks F n E k a).
Proof. apply exists_bounded;unfold fields;repeat first [apply ArithmeticTypedOffsetPrefix.state_bounded|apply fact_bounded|constructor]. Qed.
Definition expose G F n E k a X (H:derives G (tracks F n E k a))
 (go:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall s,
 derives J (fields (rename_parameters f F) (rename_term f n) (rename_term f E) (rename_term f k) (rename_term f a) s)->derives J (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>6+i) (ArithmeticFusedZeroFrameWitnesses.raised 6 (limit F) G _) Var);apply here. Defined.
Definition close G F n E k a (s:fs) (B:derives G (Le (s 2) (amount F))) (H:derives G (fields F n E k a s)):derives G (tracks F n E k a).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as t;pose proof (and_left _ _ _ t) as lk.
 pose proof (and_left _ _ _ (and_right _ _ _ t)) as ty;pose proof (and_right _ _ _ (and_right _ _ _ t)) as na.
 eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ s).
 - intros i I;destruct i as [|[|[|[|[|[|i]]]]]];try lia.
   3: exact (transitive _ _ _ _ B (ArithmeticDigitBounds.extend_left _ _ _)).
   all: eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   all: first [exact B|apply ArithmeticDiscreteOrder.reflects;first [
   exact (field_bound _ _ _ _ [s 0;s 1;s 4;unary TSort (s 5)] 0 ty)|
   exact (field_bound _ _ _ _ [s 1;s 3;s 4] 0 lk)|exact (field_bound _ _ _ _ [s 1;s 3;s 4] 1 lk)|
   exact (field_bound _ _ _ _ [s 1;s 3;s 4] 2 lk)|exact (field_bound _ _ _ _ [s 5;a] 0 na)]].
 - rewrite fields_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact H.
Defined.
End ArithmeticSelectedDeclarations.
Print Assumptions ArithmeticSelectedDeclarations.expose.
Print Assumptions ArithmeticSelectedDeclarations.close.

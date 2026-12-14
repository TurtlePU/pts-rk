(** An explicitly bounded graded decoration. The atomic-head guarantee selects
    the neutral clause at the application of a normal function. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticNumericEnvelopes ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticRankStampBudget ArithmeticRawExponentBudget
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticCallBounds ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticRankStampWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition width P:=Succ (Add (normal_bound P) (syntax_bound P)).
Definition fits P t l:=ArithmeticRawExponentBudget.result Zero (ArithmeticNumericEnvelopes.ambient (width P)) t l.
Definition carrier P:=ArithmeticRankStampBudget.carrier (width P) (normal_bound P).
Definition graph P Z:=ArithmeticRankedRedexProgram.model (carrier P) (syntax_table P) (Succ (syntax_bound P)) Z.
Definition entry P Z n t l g h:=ArithmeticRankedRedexProgram.fact Z (carrier P) Zero n t l g h.
Definition atomic P n t:=ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.AtomicNormal [n;t].
Definition payload P Z n t g l h:=And (fits P t l) (And (entry P Z n t l g h) (Imp (atomic P n t) (Eq h Zero))).
Definition output P Z n t g:=exists_block 2 (carrier P) (payload (up_parameters 2 P) (up 2 Z) (up 2 n) (up 2 t) (up 2 g) (Var 1) (Var 0)).
Lemma graph_ren P Z f:rename_formula f (graph P Z)=graph (rename_parameters f P) (rename_term f Z).
Proof. unfold graph;rewrite ArithmeticRankedRedexProgram.model_rename;reflexivity. Qed.
Lemma payload_ren P Z n t g l h f:rename_formula f (payload P Z n t g l h)=payload (rename_parameters f P)
 (rename_term f Z) (rename_term f n) (rename_term f t) (rename_term f g) (rename_term f l) (rename_term f h).
Proof. unfold payload,fits,entry,atomic;cbn [rename_formula];rewrite ArithmeticRawExponentBudget.result_rename,
 ArithmeticRankedRedexProgram.fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma payload_sub P Z n t g l h f:subst_formula f (payload P Z n t g l h)=payload (subst_parameters f P)
 (subst_term f Z) (subst_term f n) (subst_term f t) (subst_term f g) (subst_term f l) (subst_term f h).
Proof. unfold payload,fits,entry,atomic,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticRawExponentBudget.result_subst,
 ArithmeticRankedRedexProgram.fact_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma output_ren P Z n t g f:rename_formula f (output P Z n t g)=output (rename_parameters f P)
 (rename_term f Z) (rename_term f n) (rename_term f t) (rename_term f g).
Proof. unfold output;rewrite block_rename,payload_ren,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma output_sub P Z n t g f:subst_formula f (output P Z n t g)=output (subst_parameters f P)
 (subst_term f Z) (subst_term f n) (subst_term f t) (subst_term f g).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,payload_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma output_bounded P Z n t g:bounded (output P Z n t g).
Proof. unfold output,payload;apply exists_bounded;repeat first [apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition normal_width G P:derives G (Le (normal_bound P) (width P)).
Proof. apply successor_right,ArithmeticAdditionCancellation.extend_right. Defined.
Definition syntax_width G P:derives G (Le (Succ (syntax_bound P)) (width P)).
Proof. apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left. Defined.
Definition one_width G P:derives G (Le (Succ Zero) (width P)).
Proof. apply ArithmeticSuccessorDeductions.successor_monotone,zero. Defined.
Definition close G P Z n t g l h (H:derives G (payload P Z n t g l h)):derives G (output P Z n t g).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as E.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>h|_=>l end)).
 - intros [|[|i]] L;try lia;apply ArithmeticDiscreteOrder.reflects;first
 [exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [Zero;n;t;l;g;h] 5 E)|exact (ArithmeticCheckerFacts.field_bound _ _ _ Context [Zero;n;t;l;g;h] 3 E)].
 - rewrite payload_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact H.
Defined.
Definition open_output G P Z n t g X (H:derives G (output P Z n t g))
 (step:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall l h,derives K (payload (rename_parameters f P)
 (rename_term f Z) (rename_term f n) (rename_term f t) (rename_term f g) l h)->derives K (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact H]. unfold raise;eapply (step _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 (carrier P) G _) (Var 1) (Var 0));apply here. Defined.
End ArithmeticRankStampWitness.
Print Assumptions ArithmeticRankStampWitness.close.
Print Assumptions ArithmeticRankStampWitness.open_output.

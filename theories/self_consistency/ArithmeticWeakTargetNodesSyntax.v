(** One original weak head step has a quadratic structural-node bound. The property retains actual source/count models and one output-count capacity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodes ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackMassDegree.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodesSyntax.
Module ArithmeticWeakTargetNodesSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition count:=ArithmeticTermNodesProgram.fact.
Definition query:=ArithmeticTermNodesProgram.query.
Definition weak V T n t d u:=ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [n;t;d;u].
Definition square s:=Mul s s.
Definition result C H s u:=ArithmeticBoundedTermNodes.entry C H (square s) u.
Definition capacity W V C K:=Le (query (Add W V) K) C.
Definition point (W R V T C H K t n d u s:term):=Imp (count C H t s)
 (Imp (weak V T n t d u) (Imp (Le (square s) K) (result C H s u))).
Definition at_code W R V T C H K t:=ArithmeticBoundedQuantifierBlocks.alls 4 (Add V C)
 (point (up 4 W) (up 4 R) (up 4 V) (up 4 T) (up 4 C) (up 4 H) (up 4 K) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W R V T C H K:=at_code (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term C) (shift_term H) (shift_term K) (Var 0).
Lemma weak_rename V T n t d u f : rename_formula f (weak V T n t d u)=weak (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold weak;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma result_rename C H s u f : rename_formula f (result C H s u)=result (rename_term f C) (rename_term f H) (rename_term f s) (rename_term f u).
Proof. unfold result;rewrite ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma capacity_rename W V C K f : rename_formula f (capacity W V C K)=capacity (rename_term f W) (rename_term f V) (rename_term f C) (rename_term f K).
Proof. unfold capacity,query,ArithmeticTermNodesProgram.query;cbn [rename_formula];rewrite invoke_rename;reflexivity. Qed.
Lemma weak_subst V T n t d u f : subst_formula f (weak V T n t d u)=weak (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold weak,ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma result_subst C H s u f : subst_formula f (result C H s u)=result (subst_term f C) (subst_term f H) (subst_term f s) (subst_term f u).
Proof. unfold result;rewrite ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Lemma capacity_subst W V C K f : subst_formula f (capacity W V C K)=capacity (subst_term f W) (subst_term f V) (subst_term f C) (subst_term f K).
Proof. unfold capacity,query,ArithmeticTermNodesProgram.query;cbn [subst_formula];rewrite invoke_subst;reflexivity. Qed.
Lemma point_bounded W R V T C H K t n d u s : bounded (point W R V T C H K t n d u s).
Proof. apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticBoundedTermNodes.entry_bounded]]]. Qed.
Lemma at_bounded W R V T C H K t : bounded (at_code W R V T C H K t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename W R V T C H K t n d u s f : rename_formula f (point W R V T C H K t n d u s)=point (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f C) (rename_term f H) (rename_term f K) (rename_term f t) (rename_term f n) (rename_term f d) (rename_term f u) (rename_term f s).
Proof. unfold point,count;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename,weak_rename,result_rename;reflexivity. Qed.
Lemma at_rename W R V T C H K t f : rename_formula f (at_code W R V T C H K t)=at_code (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f C) (rename_term f H) (rename_term f K) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst W R V T C H K t n d u s f : subst_formula f (point W R V T C H K t n d u s)=point (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f C) (subst_term f H) (subst_term f K) (subst_term f t) (subst_term f n) (subst_term f d) (subst_term f u) (subst_term f s).
Proof. unfold point,count;cbn [subst_formula];rewrite ArithmeticTermNodesProgram.fact_subst,weak_subst,result_subst;reflexivity. Qed.
Lemma at_subst W R V T C H K t f : subst_formula f (at_code W R V T C H K t)=at_code (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f C) (subst_term f H) (subst_term f K) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W R V T C H K t : inst t (property W R V T C H K)=at_code W R V T C H K t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W R V T C H K f : rename_formula (lift_rename f) (property W R V T C H K)=
 property (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f C) (rename_term f H) (rename_term f K).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W R V T C H K : past (property W R V T C H K)=
 before (property (shift_term W) (shift_term R) (shift_term V) (shift_term T) (shift_term C) (shift_term H) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W R V T C H K t n d u s (HA:derives G (at_code W R V T C H K t))
 (HT:derives G (count C H t s)) (HF:derives G (weak V T n t d u)) (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 pose (f:=fun z=>match z with 0=>s|1=>u|2=>d|_=>n end).
 assert (BW:forall z,z<4->derives G (Le (f z) (Add V C))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold f.
 - eapply transitive;[apply reflects;exact (field_bound G H (Succ C) Context [t;s] 1 HT)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 3 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 2 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;d;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 4 G (Add V C) _ f BW HA) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HT) HF) HK).
Defined.
Definition prior G W R V T C H K t a n d u s
 (HP:derives G (before (property W R V T C H K) t)) (HL:derives G (Le (Succ a) t))
 (HT:derives G (count C H a s)) (HF:derives G (weak V T n a d u)) (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof. pose proof (use_row G _ t a HP HL) as D;rewrite property_inst in D;exact (use_at G W R V T C H K a n d u s D HT HF HK). Defined.
Definition square_monotone G s t (HS:derives G (Le s t)) : derives G (Le (square s) (square t)).
Proof. apply ArithmeticProductComparison.monotone;exact HS. Defined.
Definition source_capacity G W V C K (HQ:derives G (capacity W V C K)) : derives G (ArithmeticSubstitutionNodesSyntax.capacity W C K).
Proof. eapply transitive;[apply query_monotone;[apply extend_right|apply reflexive]|exact HQ]. Defined.
Definition output_head G W V C K t s
 (HQ:derives G (capacity W V C K)) (HT:derives G (Le t V)) (HK:derives G (Le (square s) K)) : derives G (Le (query t (square s)) C).
Proof. eapply transitive;[apply query_monotone;[eapply transitive;[exact HT|apply extend_left]|exact HK]|exact HQ]. Defined.
Definition result_count G C H s d t (EQ:derives G (Eq s d)) (HR:derives G (result C H s t)) : derives G (result C H d t).
Proof. eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply multiplication;exact EQ|apply reflexive]|exact HR]. Defined.
Definition result_output G C H s t u (EQ:derives G (Eq t u)) (HR:derives G (result C H s t)) : derives G (result C H s u).
Proof. exact (ArithmeticBoundedTermNodes.transport G C H _ t u EQ HR). Defined.

End ArithmeticWeakTargetNodesSyntax.

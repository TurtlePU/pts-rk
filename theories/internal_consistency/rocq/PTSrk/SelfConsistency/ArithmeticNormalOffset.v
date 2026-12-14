(** Bounded EA induction preserves Normal and AtomicNormal under every
    allowed direct offset, in one fixed normalized relation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds
 ArithmeticNormalShift ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax
 ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero ArithmeticOffsetShiftTotality ArithmeticOffsetShiftEnvelopes
 ArithmeticOffsetScopeOperations ArithmeticNormalOffsetSyntax.
Module ArithmeticNormalOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup
 ArithmeticNormalOffsetSyntax.ArithmeticNormalOffsetSyntax.
Definition limit W:=both_head (Add W W) W.
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit;rewrite both_rename;reflexivity. Qed.
Definition head_bound G W V n u (HC:derives G (Le (limit W) V))
 (HN:derives G (Le n (Add W W))) (HU:derives G (Le u W)) : derives G (Le (both_head n u) V).
Proof.
 eapply transitive;[|exact HC].
 unfold limit,both_head;apply ArithmeticAdditionOrder.monotone;
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HU|apply reflexive]]|
 apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HU|apply reflexive]]].
Defined.
Definition zero_value G q P V T n k t u (HM:derives G (conditions P))
 (HN:derives G (normal q V T n t)) (HU:derives G (renamed P k Zero t u)) :
 derives G (normal q V T (Add n Zero) u).
Proof.
 eapply two_equal;[apply symmetry,arithmetic,addition_zero|
 apply symmetry;exact (ArithmeticOffsetShiftZero.zero_identity G P k t u HM HU)|exact HN].
Defined.
Definition zero_range G q P V T n k t (HM:derives G (conditions P))
 (HN:derives G (normal q V T n t)) : derives G (range q P V T n k t Zero).
Proof.
 pose proof (push 1 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (offset_bound P) G _ HN) as PN;unfold raise in PN;rewrite normal_rename in PN.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply zero_value;[relax PM|relax PN|apply here].
Defined.
Definition successor_value G q P V T B A n k d t u v
 (HM:derives G (conditions P))
 (MN:derives G (ArithmeticNormalizedFacts.model V (completion_table P) (Succ (completion_bound P)) T (Succ V)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P)))
 (CV:derives G (Le (limit (offset_bound P)) V)) (HD:derives G (Le (Succ d) B))
 (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HN:derives G (normal q V T (Add n d) v))
 (HS:derives G (shifted P k v u)) (HU:derives G (renamed P k (Succ d) t u)) :
 derives G (normal q V T (Add n (Succ d)) u).
Proof.
 assert (Bn:derives G (Le (Succ (Add n d)) (Add (offset_bound P) (offset_bound P)))).
 { eapply left_equality;[apply arithmetic,addition_successor|].
   apply ArithmeticAdditionOrder.monotone;
   [exact (ArithmeticOffsetScopeOperations.source_length G P B A n t HC HF)|
    eapply transitive;[exact HD|exact (ArithmeticOffsetScopeOperations.source_bound G P B HC)]]. }
 pose proof (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P k (Succ d) t u 3 HU) as Bu.
 eapply two_equal;[apply symmetry,arithmetic,addition_successor|apply eq_reflexivity|].
 eapply ArithmeticNormalShift.normal_shift;
 [exact (completion_model G P HM)|exact MN|exact HN|exact HS|
  exact (ArithmeticOffsetScopeOperations.scope_head G P _ u CS Bn Bu)|exact (head_bound G _ V _ u CV Bn Bu)].
Defined.
Definition successor_point G q P V T B A n k d t u
 (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model V (completion_table P) (Succ (completion_bound P)) T (Succ V)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P)))
 (CV:derives G (Le (limit (offset_bound P)) V)) (HD:derives G (Le (Succ d) B))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HP:derives G (range q P V T n k t d)) (HU:derives G (renamed P k (Succ d) t u)) :
 derives G (normal q V T (Add n (Succ d)) u).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (renaming _ _ S CS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticOffsetScopeOperations.limit_rename in PS.
 pose proof (renaming _ _ S CV) as PV;cbn [rename_formula] in PV;rewrite limit_rename in PV.
 pose proof (renaming _ _ S HD) as PD.
 pose proof (renaming _ _ S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ S HP) as PP;rewrite range_rename in PP.
 pose proof (renaming _ _ S HU) as PU;rewrite renamed_rename in PU.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B A (offset_bound P) (syntax_table P) (offset_table P)
 d n k t MA (original_model G P HM) (offset_model G P HM) HC (forget_successor G d B HD) HK HF)|].
 unfold shift_formula;rewrite normal_rename;cbn [rename_term].
 match goal with |-derives ?C _=>assert (Hmid:derives C
 (renamed (rename_parameters S P) (shift_term k) (shift_term d) (shift_term t) (Var 0)))
 by (eapply and_right;eapply and_right;apply here) end.
 eapply (successor_value _ q (rename_parameters S P));[relax PM|relax PN|relax PC|relax PS|relax PV|relax PD|relax PF| | |relax PU].
 - eapply use_range;[relax PP|exact Hmid].
 - exact (ArithmeticOffsetShiftCoherence.adjacent _ _ _ _ _ _ _ (under _ _ _ PM) Hmid (under _ _ _ PU)).
Defined.
Definition successor_range G q P V T B A n k d t
 (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model V (completion_table P) (Succ (completion_bound P)) T (Succ V)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P)))
 (CV:derives G (Le (limit (offset_bound P)) V)) (HD:derives G (Le (Succ d) B))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HP:derives G (range q P V T n k t d)) : derives G (range q P V T n k t (Succ d)).
Proof.
 pose proof (push 1 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (offset_bound P) G _ MA) as PA;unfold raise in PA;rewrite model_rename in PA.
 pose proof (push 1 (offset_bound P) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 1 (offset_bound P) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (push 1 (offset_bound P) G _ CS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticOffsetScopeOperations.limit_rename in PS.
 pose proof (push 1 (offset_bound P) G _ CV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite limit_rename in PV.
 pose proof (push 1 (offset_bound P) G _ HD) as PD.
 pose proof (push 1 (offset_bound P) G _ HK) as PK.
 pose proof (push 1 (offset_bound P) G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (push 1 (offset_bound P) G _ HP) as PP;unfold raise in PP;rewrite range_rename in PP.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply successor_point;[relax PM|relax PA|relax PN|relax PC|relax PS|relax PV|relax PD|relax PK|relax PF|relax PP|apply here].
Defined.
Definition all_normal G q P V T B A n k t
 (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model V (completion_table P) (Succ (completion_bound P)) T (Succ V)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P)))
 (CV:derives G (Le (limit (offset_bound P)) V)) (HK:derives G (Le k n))
 (HF:derives G (fact A (Succ B) Scope [n;t])) (HN:derives G (normal q V T n t)) :
 derives G (All (property q P V T B n k t)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;eapply zero_range;[relax HM|relax HN]|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MA) as PA;rewrite model_rename in PA.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (renaming _ _ S CS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticOffsetScopeOperations.limit_rename in PS.
 pose proof (renaming _ _ S CV) as PV;cbn [rename_formula] in PV;rewrite limit_rename in PV.
 pose proof (renaming _ _ S HK) as PK.
 pose proof (renaming _ _ S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax PM|relax PA|relax PN|relax PC|relax PS|relax PV|apply here|relax PK|relax PF|].
 eapply imp_elim;[apply under,here|apply forget_successor,here].
Defined.
Definition normal_offset G q P V T B A n k d t u
 (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model V (completion_table P) (Succ (completion_bound P)) T (Succ V)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (ArithmeticOffsetScopeOperations.limit (offset_bound P)) (completion_bound P)))
 (CV:derives G (Le (limit (offset_bound P)) V)) (HK:derives G (Le k n))
 (HF:derives G (fact A (Succ B) Scope [n;t])) (HN:derives G (normal q V T n t))
 (HD:derives G (Le d B)) (HU:derives G (renamed P k d t u)) : derives G (normal q V T (Add n d) u).
Proof.
 pose proof (all_elim G _ d (all_normal G q P V T B A n k t HM MA MN HC CS CV HK HF HN)) as H;
 rewrite property_inst in H;exact (use_range G q P V T n k t d u (imp_elim _ _ _ H HD) HU).
Defined.
Definition universal q : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (conditions (OffsetShiftCoherenceParameters (Var 13) (Var 12) (Var 11) (Var 10) (Var 9))) (Imp (model (Var 6) (Var 5) (Succ (Var 6))) (Imp (ArithmeticNormalizedFacts.model (Var 8) (Var 9) (Succ (Var 12)) (Var 7) (Succ (Var 8))) (Imp (Le (ArithmeticOffsetShiftEnvelopes.limit (Var 6)) (Var 13)) (Imp (Le (ArithmeticOffsetScopeOperations.limit (Var 13)) (Var 12)) (Imp (Le (limit (Var 13)) (Var 8)) (Imp (Le (Var 3) (Var 4)) (Imp (fact (Var 5) (Succ (Var 6)) Scope [(Var 4);(Var 1)]) (Imp (normal q (Var 8) (Var 7) (Var 4) (Var 1)) (Imp (Le (Var 2) (Var 6)) (Imp (renamed (OffsetShiftCoherenceParameters (Var 13) (Var 12) (Var 11) (Var 10) (Var 9)) (Var 3) (Var 2) (Var 1) (Var 0)) (normal q (Var 8) (Var 7) (Add (Var 4) (Var 2)) (Var 0))))))))))))))))))))))))))).
Proof. do 14 apply all_intro;do 11 apply imp_intro;eapply (normal_offset _ q (OffsetShiftCoherenceParameters (Var 13) (Var 12) (Var 11) (Var 10) (Var 9)) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticNormalOffset.
Print Assumptions ArithmeticNormalOffset.all_normal.
Print Assumptions ArithmeticNormalOffset.normal_offset.
Print Assumptions ArithmeticNormalOffset.universal.

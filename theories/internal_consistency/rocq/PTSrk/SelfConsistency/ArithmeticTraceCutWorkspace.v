(** The trace witness itself belongs to the doubled cut. Its supplied tower starts an entire cubic normalization budget above the original checker carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticSubstitutionComposition ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticDomainSyntax
 ArithmeticDoubleTowerDomain ArithmeticTowerSyntax ArithmeticTowerDeductions ArithmeticHalvingDeductions
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCutCubicHeight ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews ArithmeticBottomBinarySize ArithmeticBinaryLength ArithmeticCheckerFacts
 ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseAssignments ArithmeticWitnessAssignments
 ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticCheckerArithmetization ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockSubstitution ArithmeticTraceInputBounds ArithmeticCutTreeBudget ArithmeticTowerDigitGrowth ArithmeticWorkerBodyRows ArithmeticTowerRowSyntax ArithmeticQuarterGrowth ArithmeticHalvingOrder ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticCallBounds ArithmeticDigitBounds ArithmeticExponentLaws.
Module ArithmeticTraceCutWorkspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticTowerSyntax.ArithmeticTowerSyntax
 ArithmeticHalvingDeductions.ArithmeticHalvingDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCutCubicHeight.ArithmeticCutCubicHeight
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.

Import ArithmeticWorkerBodyRows.ArithmeticWorkerBodyRows ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticCutTreeBudget.ArithmeticCutTreeBudget.
Definition doubled_query G p : derives G (Le (Add p p) (invoke BottomQuery [p])).
Proof.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 change (derives G (Le (Add p p) (pair_term p Zero)));unfold pair_term.
 apply ArithmeticAdditionOrder.left_monotone;eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticPairDeductions.square_lower].
Defined.
Definition trace_bound G (A:derives G (embed ArithmeticCheckerArithmetization.A)) : derives G (Le (Add (Var 1) (Var 1)) (Var 0)).
Proof.
 eapply transitive;[apply doubled_query|].
 pose proof (ArithmeticTraceInputBounds.predicate_query_bound G ArithmeticCheckerRules.program (invoke BottomQuery [Var 0]) A) as D.
 unfold shift_term in D;rewrite invoke_rename in D;exact D.
Defined.
Definition budget G w p l h q (H:derives G (half w h)) (Q:derives G (half h q))
 (big:derives G (Le (numeral 64) l)) (bits:derives G (Le (Exp l) p)) (W:derives G (Le (Add p p) w)) :
 derives G (And (Le (Add q (height l)) h) (Le w (Exp q))).
Proof.
 assert (PH:derives G (Le p h)).
 { apply ArithmeticHalvingOrder.double_cancel;eapply ArithmeticOrderDeductions.transitive;[exact W|apply ArithmeticHalvingOrder.upper;exact H]. }
 assert (WL:derives G (Le (numeral 64) w)).
 { eapply transitive;[exact big|];eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|].
   eapply transitive;[exact bits|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact W]. }
 apply and_intro.
 - eapply transitive;[|exact (ArithmeticHalvingOrder.lower _ _ _ Q)].
   apply ArithmeticAdditionOrder.right_monotone;eapply below_half;[exact big|eapply transitive;[exact bits|exact PH]|exact Q].
 - apply ArithmeticCallBounds.forget_successor;eapply and_right;eapply and_right;exact (ArithmeticQuarterGrowth.quarters G w h q H Q WL).
Defined.
Definition reserve w l h M b T:=BEx h (And (Le (Add (Var 0) (height (shift_term l))) (shift_term h))
  (above (shift_term T) (shift_term b) (shift_term M) (Var 0) (shift_term w))).
Lemma reserve_rename w l h M b T f : rename_formula f (reserve w l h M b T)=reserve (rename_term f w) (rename_term f l)
 (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T).
Proof. unfold reserve,BEx;cbn [rename_formula rename_term];rewrite above_rename,height_rename,!rename_shift;reflexivity. Qed.
Lemma reserve_subst w l h M b T s : subst_formula s (reserve w l h M b T)=reserve (subst_term s w) (subst_term s l)
 (subst_term s h) (subst_term s M) (subst_term s b) (subst_term s T).
Proof. unfold reserve,BEx;cbn [subst_formula subst_term];rewrite above_subst,height_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition entry G w l h M b T q (Sg:derives G (segment h M b T))
 (Q:derives G (And (Le (Add q (height l)) h) (Le w (Exp q)))) : derives G (reserve w l h M b T).
Proof.
 assert (L:derives G (Le q h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply and_left;exact Q]).
 pose proof (ArithmeticTowerDigitGrowth.lower _ _ _ _ _ _ Sg L) as D.
 pose proof (renaming _ _ S L) as SL;pose proof (renaming _ _ S (and_left _ _ _ Q)) as SR;pose proof (renaming _ _ S (and_right _ _ _ Q)) as SW.
 eapply ex_elim;[exact D|];unfold shift_formula;rewrite reserve_rename;unfold reserve;apply (ex_intro _ _ (shift_term q)).
 unfold inst;cbn [subst_formula subst_term];rewrite above_subst,height_subst,!instantiate_shift_term.
 apply and_intro;[apply under;exact SL|apply and_intro;[apply under;exact SR|]].
 eapply (witness _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|].
 eapply transitive;[apply under;exact SW|eapply and_right;eapply and_right;apply here].
Defined.
Definition from_segment G w p l h M b T (Sg:derives G (segment h M b T)) (H:derives G (half w h))
 (big:derives G (Le (numeral 64) l)) (bits:derives G (Le (Exp l) p)) (W:derives G (Le (Add p p) w)) :
 derives G (reserve w l h M b T).
Proof.
 pose proof (renaming _ _ S Sg) as SG;rewrite segment_rename in SG.
 pose proof (renaming _ _ S H) as SH;pose proof (renaming _ _ S big) as SB;pose proof (renaming _ _ S bits) as SS;pose proof (renaming _ _ S W) as SW.
 eapply ex_elim;[exact (all_elim G _ h (closed G _ ArithmeticHalvingDeductions.total_all))|];unfold shift_formula;rewrite reserve_rename.
 eapply (entry _ _ _ _ _ _ _ (Var 0));[apply under;exact SG|eapply (budget _ _ (shift_term p));[apply under;exact SH|eapply and_right;apply here|apply under;exact SB|apply under;exact SS|apply under;exact SW]].
Defined.
Definition stage w l h M b T:=And (segment h M b T) (reserve w l h M b T).
Definition stages w l h:=ArithmeticQuantifierBlocks.exists_block 3
 (stage (up 3 w) (up 3 l) (up 3 h) (Var 2) (Var 1) (Var 0)).
Definition funded w l:=Ex (And (half (shift_term w) (Var 0)) (stages (shift_term w) (shift_term l) (Var 0))).
Lemma stages_rename w l h f : rename_formula f (stages w l h)=stages (rename_term f w) (rename_term f l) (rename_term f h).
Proof. unfold stages,stage;cbn [ArithmeticQuantifierBlocks.exists_block rename_formula];rewrite segment_rename,reserve_rename;change (lift_rename (lift_rename (lift_rename f))) with (lift_many 3 f);rewrite !(ArithmeticBoundedClauseSyntax.up_rename 3);reflexivity. Qed.
Lemma stages_subst w l h s : subst_formula s (stages w l h)=stages (subst_term s w) (subst_term s l) (subst_term s h).
Proof. unfold stages,stage;cbn [ArithmeticQuantifierBlocks.exists_block subst_formula];rewrite segment_subst,reserve_subst;change (lift_subst (lift_subst (lift_subst s))) with (lifts 3 s);rewrite !(lifted_up 3);reflexivity. Qed.
Lemma funded_rename w l f : rename_formula f (funded w l)=funded (rename_term f w) (rename_term f l).
Proof. unfold funded,half;cbn [rename_formula rename_term];rewrite stages_rename,!rename_shift;reflexivity. Qed.
Lemma funded_subst w l s : subst_formula s (funded w l)=funded (subst_term s w) (subst_term s l).
Proof. unfold funded,half;cbn [subst_formula subst_term];rewrite stages_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Local Definition introduce k : forall G A s,derives G (subst_formula s A)->
 derives G (subst_formula (ArithmeticBoundedBlockSubstitution.tail k s) (ArithmeticQuantifierBlocks.exists_block k A)).
Proof.
 induction k;intros G A s D;[exact D|];cbn [ArithmeticQuantifierBlocks.exists_block subst_formula].
 apply (ex_intro _ _ (s k));rewrite ArithmeticBoundedBlockSubstitution.body_inst,ArithmeticBoundedBlockSubstitution.tail_cons.
 apply IHk;exact D.
Defined.
Definition from_available G w p l h (AV:derives G (available h)) (H:derives G (half w h))
 (big:derives G (Le (numeral 64) l)) (bits:derives G (Le (Exp l) p)) (W:derives G (Le (Add p p) w)) : derives G (stages w l h).
Proof.
 pose (f:=fun i=>3+i).
 pose proof (renaming _ _ f H) as PH;pose proof (renaming _ _ f big) as PL;pose proof (renaming _ _ f bits) as PB;pose proof (renaming _ _ f W) as PW.
 eapply (ArithmeticQuantifierBlocks.eliminate_block 3);[|exact AV].
 unfold raise;rewrite stages_rename;unfold stages.
 pose (a:=fun z=>Var z).
 rewrite <-(tail_formula 3 a (ArithmeticQuantifierBlocks.exists_block 3 _)).
 apply introduce;unfold stage;cbn [subst_formula];rewrite segment_subst,reserve_subst,!assign_up;apply and_intro;[apply here|].
 eapply (from_segment _ _ (up 3 p));[apply here|apply under;exact PH|apply under;exact PL|apply under;exact PB|apply under;exact PW].
Defined.
Definition from_cut G w p l (D:derives G (cut w)) (big:derives G (Le (numeral 64) l))
 (bits:derives G (Le (Exp l) p)) (W:derives G (Le (Add p p) w)) : derives G (funded w l).
Proof.
 rewrite cut_shape in D.
 pose proof (renaming _ _ S big) as L;pose proof (renaming _ _ S bits) as B;pose proof (renaming _ _ S W) as Q.
 eapply ex_elim;[exact D|];unfold shift_formula;rewrite funded_rename.
 unfold funded;apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula];rewrite stages_subst,!instantiate_shift_term;unfold half;cbn [subst_formula subst_term];rewrite !instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|].
 eapply (from_available _ _ (shift_term p));[eapply (ArithmeticTowerDeductions.exists_available _ 0);eapply and_right;apply here|eapply and_left;apply here|apply under;exact L|apply under;exact B|apply under;exact Q].
Defined.
End ArithmeticTraceCutWorkspace.
Print Assumptions ArithmeticTraceCutWorkspace.trace_bound.
Print Assumptions ArithmeticTraceCutWorkspace.from_segment.
Print Assumptions ArithmeticTraceCutWorkspace.from_cut.

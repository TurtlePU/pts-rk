(** Structural induction on the literal proof code. Each rule premise carries its own strictly smaller accepted child and its bounded induction result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticHornOperatorActions ArithmeticClauseAssignments ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticBoundedBlockSubstitution ArithmeticBoundedHornOperator ArithmeticCheckerInversion.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGenerationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.
Module ArithmeticSourceTreeInduction.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCheckerRules.ArithmeticCheckerRules.
Import ArithmeticTypedSourceGenerationRules.ArithmeticTypedSourceGenerationRules.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Record layout cl:=Layout {rule_code:term; judgment:term; subgoals:list term;
 head_agreement:head cl=invoke Rule [rule_code;judgment;codes subgoals]}.
Arguments rule_code {_}.
Arguments judgment {_}.
Arguments subgoals {_}.
Arguments head_agreement {_}.
Fixpoint layouts cs:Type:=match cs with []=>unit|c::cs=>(layout c*layouts cs)%type end.
Definition all_layouts:layouts ArithmeticCheckerRules.rules.
Proof.
 cbv [ArithmeticCheckerRules.rules layouts].
 repeat first [split|exact tt|
  lazymatch goal with |-layout ?cl=> let a:=eval cbv beta iota zeta delta [head cl make] in (head cl) in
   lazymatch a with invoke Rule [?r;?j;codes ?js]=>exact (Layout cl r j js eq_refl) end end].
Defined.
Definition certificate G e := derives G (model (e 0) (e 1) (Succ (e 0))).
Definition assumptions G A (e:nat->term):=derives G (subst_formula e A).
Definition local I A cl (shape:layout cl):=forall G e c cs,
 assumptions G A e -> certificate G e ->
 derives G (Eq (pair_term (judgment shape) (pair_term (rule_code shape) cs)) c)->
 derives G (source e c (judgment shape))->
 derives G (fact (e 1) (Succ (e 0)) Children [cs;codes (subgoals shape)])->
 derives G (ArithmeticClauseInvariant.tests cl)->
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate (e 1) (Succ (e 0))) (premises cl))->
 derives G (forest I e cs (subgoals shape))->derives G (result I e c (judgment shape)).
Fixpoint cases_for I A cs : layouts cs->Type:=match cs return layouts cs->Type with
 |[]=>fun _=>unit|cl::cs=>fun shapes=>(local I A cl (fst shapes)*cases_for I A cs (snd shapes))%type end.
Definition rule_cases I A:=cases_for I A ArithmeticCheckerRules.rules all_layouts.

Definition local_with_prior I A cl (shape:layout cl):=forall G e c cs,
 assumptions G A e -> certificate G e ->
 derives G (Eq (pair_term (judgment shape) (pair_term (rule_code shape) cs)) c)->
 derives G (source e c (judgment shape))->
 derives G (fact (e 1) (Succ (e 0)) Children [cs;codes (subgoals shape)])->
 derives G (ArithmeticClauseInvariant.tests cl)->
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate (e 1) (Succ (e 0))) (premises cl))->
 derives G (before (property I e) c)->
 derives G (forest I e cs (subgoals shape))->derives G (result I e c (judgment shape)).
Fixpoint cases_with_prior I A cs : layouts cs->Type:=match cs return layouts cs->Type with
 |[]=>fun _=>unit|cl::cs=>fun shapes=>(local_with_prior I A cl (fst shapes)*cases_with_prior I A cs (snd shapes))%type end.
Definition rule_cases_with_prior I A:=cases_with_prior I A ArithmeticCheckerRules.rules all_layouts.

Definition retain_cases cs:forall I A shapes,cases_for I A cs shapes->cases_with_prior I A cs shapes.
Proof.
 induction cs as [|cl cs IH];intros I A shapes C;[exact tt|].
 split;[intros G e c xs H M E F K T V _ P;exact (fst C G e c xs H M E F K T V P)|exact (IH I A (snd shapes) (snd C))].
Defined.

Lemma result_inst I e c j : inst j (result I (acted S e) (shift_term c) (Var 0))=result I e c j.
Proof. unfold inst;rewrite result_subst,ArithmeticEquality.instantiate_shift_term;apply result_ext;intro i;apply ArithmeticEquality.instantiate_shift_term. Qed.
Definition retarget G I e c j k (E:derives G (Eq j k)) (Y:derives G (result I e c j)) : derives G (result I e c k).
Proof.
 pose proof (eq_subst G j k (result I (acted S e) (shift_term c) (Var 0))) as K;rewrite !result_inst in K;exact (K E Y).
Defined.
Definition restrict_before G A c s (L:derives G (Le s c)) (P:derives G (before A c)):derives G (before A s).
Proof.
 pose proof (fresh_all G _ P) as F;pose proof (renaming _ _ S L) as K.
 apply all_intro,imp_intro,imp_intro;eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact F|]|].
 - eapply transitive;[apply under,here|do 2 apply under;exact K].
 - eapply transitive;[apply here|do 2 apply under;exact K].
Defined.
Definition children_below G j r cs c (H:derives G (Eq (pair_term j (pair_term r cs)) c)):derives G (Le cs c).
Proof. eapply right_equality;[exact H|];eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. Defined.
Definition from_rule_with_prior G I A e c j r cs js cl (shape:layout cl) (C:local_with_prior I A cl shape)
 (HH:assumptions G A e) (M:certificate G e) (F:derives G (source e c j))
 (P:derives G (before (property I e) c)) (N:derives G (node_point (e 0) (e 1) c j r cs js)) :
 branch cl G (e 0) (e 1) (Succ (e 0)) (invoke Rule [r;j;js]) (result I e c j).
Proof.
 set (k:=local_count cl).
 pose proof (push k (e 0) G _ HH) as H;unfold raise in H;rewrite rename_subst_formula in H.
 pose proof (push k (e 0) G _ M) as K;unfold raise in K;rewrite model_rename in K.
 pose proof (push k (e 0) G _ F) as Q;unfold raise in Q;rewrite source_rename in Q.
 pose proof (push k (e 0) G _ P) as B;unfold raise in B;rewrite before_rename,property_rename in B.
 pose proof (push k (e 0) G _ N) as D;unfold raise in D;rewrite node_point_rename in D.
 unfold branch,raise;rewrite result_rename;fold k.
 match goal with |-derives (?Y::?E) _=>pose proof (here E Y) as matrix_fact end.
 pose (raw:=[rule_code shape;judgment shape;codes (subgoals shape)]).
 pose proof (argument _ cl (e 1) (Succ (e 0)) Rule raw [r;j;js] 0 (head_agreement shape) matrix_fact) as ER.
 pose proof (argument _ cl (e 1) (Succ (e 0)) Rule raw [r;j;js] 1 (head_agreement shape) matrix_fact) as EJ.
 pose proof (argument _ cl (e 1) (Succ (e 0)) Rule raw [r;j;js] 2 (head_agreement shape) matrix_fact) as ES.
 cbn [raw nth] in ER,EJ,ES.
 pose (env:=acted (fun i=>k+i) e).
 pose proof (and_left _ _ _ D) as DE;pose proof (and_right _ _ _ (and_right _ _ _ D)) as DC.
 match goal with |-derives ?J _=>assert (CS:derives J (fact (env 1) (Succ (env 0)) Children [up k cs;codes (subgoals shape)])) end.
 { eapply two_equal;[apply eq_reflexivity|apply symmetry;exact ES|apply under;exact DC]. }
 eapply retarget;[exact EJ|]. apply (C _ env (up k c) (up k cs)).
 - apply under;exact H.
 - apply under;exact K.
 - eapply ArithmeticEquality.transitivity;[|apply under;exact DE]. apply pair_equal;[exact EJ|apply pair_equal;[exact ER|apply eq_reflexivity]].
 - eapply two_equal;[apply eq_reflexivity|apply symmetry;exact EJ|apply under;exact Q].
 - exact CS.
 - eapply and_left;eapply and_right;exact matrix_fact.
 - do 2 eapply and_right;exact matrix_fact.
 - apply under;exact B.
 - eapply from_children;[reflexivity|apply under;exact K| |apply reflexive|exact CS].
   eapply restrict_before;[eapply children_below;apply under;exact DE|apply under;exact B].
Defined.
Definition from_rule G I A e c j r cs js cl (shape:layout cl) (C:local I A cl shape)
 (HH:assumptions G A e) (M:certificate G e) (F:derives G (source e c j))
 (P:derives G (before (property I e) c)) (N:derives G (node_point (e 0) (e 1) c j r cs js)) :
 branch cl G (e 0) (e 1) (Succ (e 0)) (invoke Rule [r;j;js]) (result I e c j).
Proof. eapply from_rule_with_prior;[|exact HH|exact M|exact F|exact P|exact N].
 intros J ev y xs H K E T B V Q _ C0;exact (C J ev y xs H K E T B V Q C0). Defined.
Definition all_branches_with_prior cs : forall I A shapes G e c j r xs js,
 cases_with_prior I A cs shapes->assumptions G A e->certificate G e->derives G (source e c j)->
 derives G (before (property I e) c)->derives G (node_point (e 0) (e 1) c j r xs js)->
 branches cs G (e 0) (e 1) (Succ (e 0)) (invoke Rule [r;j;js]) (result I e c j).
Proof. induction cs as [|cl cs IH];intros I A shapes G e c j r xs js C H M F P N;[exact tt|].
 split;[exact (from_rule_with_prior G I A e c j r xs js cl (fst shapes) (fst C) H M F P N)|
 exact (IH I A (snd shapes) G e c j r xs js (snd C) H M F P N)]. Defined.
Definition all_branches cs : forall I A shapes G e c j r xs js,
 cases_for I A cs shapes->assumptions G A e->certificate G e->derives G (source e c j)->
 derives G (before (property I e) c)->derives G (node_point (e 0) (e 1) c j r xs js)->
 branches cs G (e 0) (e 1) (Succ (e 0)) (invoke Rule [r;j;js]) (result I e c j).
Proof. intros I A shapes G e c j r xs js C H M F P N;eapply all_branches_with_prior;[exact (retain_cases cs I A shapes C)|exact H|exact M|exact F|exact P|exact N]. Defined.
Definition inspect_with_prior G I A e c j (C:rule_cases_with_prior I A) (H:assumptions G A e) (M:certificate G e)
 (P:derives G (before (property I e) c)) (F:derives G (source e c j)) : derives G (result I e c j).
Proof.
 pose proof (push 3 (e 0) G _ H) as HH;unfold raise in HH;rewrite rename_subst_formula in HH.
 pose proof (push 3 (e 0) G _ M) as K;unfold raise in K;rewrite model_rename in K.
 pose proof (push 3 (e 0) G _ F) as Q;unfold raise in Q;rewrite source_rename in Q.
 pose proof (push 3 (e 0) G _ P) as B;unfold raise in B;rewrite before_rename,property_rename in B.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (unpack_node G (e 0) (e 1) c j M F)].
 unfold raise;rewrite result_rename;pose (env:=acted (fun i=>3+i) e).
 eapply (checker _ Rule _ _ _ [Var 2;up 3 j;Var 0]);[|apply under;exact K| |].
 - eapply (all_branches_with_prior ArithmeticCheckerRules.rules I A all_layouts _ env (up 3 c) (up 3 j) (Var 2) (Var 1) (Var 0));
   [exact C|apply under;exact HH|apply under;exact K|apply under;exact Q|apply under;exact B|apply here].
 - eapply and_left;eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_left;eapply and_right;apply here.
Defined.
Definition inspect G I A e c j (C:rule_cases I A) (H:assumptions G A e) (M:certificate G e)
 (P:derives G (before (property I e) c)) (F:derives G (source e c j)) : derives G (result I e c j).
Proof. exact (inspect_with_prior G I A e c j (retain_cases _ I A all_layouts C) H M P F). Defined.
Theorem all_codes_with_prior G I A e (HI:bounded I) (C:rule_cases_with_prior I A) (H:assumptions G A e) (M:certificate G e):
 derives G (All (property I e)).
Proof.
 apply course_of_values;[apply property_bounded,HI|].
 pose proof (renaming _ _ S H) as HH;rewrite rename_subst_formula in HH.
 pose proof (renaming _ _ S M) as K;rewrite model_rename in K.
 apply all_intro,imp_intro.
 match goal with |- derives (?B::?J) _=>assert (P:derives (B::J) (before (property I (acted S e)) (Var 0))) by
  (change (derives (B::J) (before (property I (acted S e)) (Var 0)));rewrite <-property_rename;apply here) end.
 pose proof (renaming _ _ S P) as PP;rewrite before_rename,property_rename in PP.
 apply all_intro,imp_intro,imp_intro.
 eapply (inspect_with_prior _ I A (acted S (acted S e)) (Var 1) (Var 0));[exact C| | |do 2 apply under;exact PP|apply here].
 - do 3 apply under;pose proof (renaming _ _ S HH) as HK;rewrite rename_subst_formula in HK;exact HK.
 - do 3 apply under;pose proof (renaming _ _ S K) as KM;rewrite model_rename in KM;exact KM.
Qed.
Theorem all_codes G I A e (HI:bounded I) (C:rule_cases I A) (H:assumptions G A e) (M:certificate G e):
 derives G (All (property I e)).
Proof. exact (all_codes_with_prior G I A e HI (retain_cases _ I A all_layouts C) H M). Qed.
Theorem tree_with_prior G I A e c j (HI:bounded I) (C:rule_cases_with_prior I A) (H:assumptions G A e) (M:certificate G e)
 (F:derives G (source e c j)) : derives G (result I e c j).
Proof. pose proof (all_elim _ _ c (all_codes_with_prior G I A e HI C H M)) as Y;rewrite property_inst in Y;eapply at_row;assumption. Qed.
Theorem tree G I A e c j (HI:bounded I) (C:rule_cases I A) (H:assumptions G A e) (M:certificate G e)
 (F:derives G (source e c j)) : derives G (result I e c j).
Proof. pose proof (all_elim _ _ c (all_codes G I A e HI C H M)) as Y;rewrite property_inst in Y;eapply at_row;assumption. Qed.
End ArithmeticSourceTreeInduction.
Print Assumptions ArithmeticSourceTreeInduction.all_codes.
Print Assumptions ArithmeticSourceTreeInduction.tree.

Print Assumptions ArithmeticSourceTreeInduction.tree_with_prior.

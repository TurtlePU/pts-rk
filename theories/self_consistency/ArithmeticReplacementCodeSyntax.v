(** The exponent varies in the recursive calls, so it is quantified
    under a fixed reserve. The induction formula remains bounded in EA. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeBudget ArithmeticEnvironmentCodeEnvelope
 ArithmeticEnvironmentMapScopeSyntax ArithmeticEnvironmentMapScope ArithmeticEnvironmentNodesPreservation ArithmeticEnvironmentLookupReconstruction ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeReserves ArithmeticTermNodesPositive.
Module ArithmeticReplacementCodeSyntax.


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

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.
Import ArithmeticReplacementCodeSetup.ArithmeticReplacementCodeSetup.
Import ArithmeticReplacementCodeReserves.ArithmeticReplacementCodeReserves.

Definition count P t s:=ArithmeticTermNodesProgram.fact (node_bound P) (node_table P) t s.
Definition replacement P U n E t u:=ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Replace [n;E;t;u].
Lemma count_rename P t s f : rename_formula f (count P t s)=count (rename_parameters f P) (rename_term f t) (rename_term f s).
Proof. unfold count;rewrite ArithmeticTermNodesProgram.fact_rename;reflexivity. Qed.
Lemma count_subst P t s f : subst_formula f (count P t s)=count (subst_parameters f P) (subst_term f t) (subst_term f s).
Proof. unfold count;rewrite ArithmeticTermNodesProgram.fact_subst;reflexivity. Qed.
Lemma replacement_rename P U n E t u f : rename_formula f (replacement P U n E t u)=replacement (rename_parameters f P) (rename_term f U) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma replacement_subst P U n E t u f : subst_formula f (replacement P U n E t u)=replacement (subst_parameters f P) (subst_term f U) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f u).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Definition inputs P U K L C t n l E u s e:=And (scoped P n l E) (And (listed P E) (And (count P t s) (And (replacement P U n E t u) (And (reserves P K L C n l s e) (And (envelope e E) (envelope e t)))))).
Definition data_scope G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (scoped P n l E).
Proof. eapply and_left;exact HI. Defined.
Definition data_list G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (listed P E).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition data_count G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (count P t s).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HI. Defined.
Definition data_replacement G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (replacement P U n E t u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition data_reserves G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (reserves P K L C n l s e).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition data_environment G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (envelope e E).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition data_source G P U K L C t n l E u s e (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (envelope e t).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Lemma inputs_rename P U K L C t n l E u s e f : rename_formula f (inputs P U K L C t n l E u s e)=inputs (rename_parameters f P) (rename_term f U) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f t) (rename_term f n) (rename_term f l) (rename_term f E) (rename_term f u) (rename_term f s) (rename_term f e).
Proof. unfold inputs;cbn [rename_formula];rewrite scoped_rename,listed_rename,count_rename,replacement_rename,reserves_rename;reflexivity. Qed.
Lemma inputs_subst P U K L C t n l E u s e f : subst_formula f (inputs P U K L C t n l E u s e)=inputs (subst_parameters f P) (subst_term f U) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f t) (subst_term f n) (subst_term f l) (subst_term f E) (subst_term f u) (subst_term f s) (subst_term f e).
Proof. unfold inputs;cbn [subst_formula];rewrite scoped_subst,listed_subst,count_subst,replacement_subst,reserves_subst;reflexivity. Qed.
Definition inputs_n G P U K L C t n l E u s e z (HE:derives G (Eq n z)) (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (inputs P U K L C t z l E u s e).
Proof. pose proof (eq_subst G n z (inputs (rename_parameters Datatypes.S P) (shift_term U) (shift_term K) (shift_term L) (shift_term C) (shift_term t) (Var 0) (shift_term l) (shift_term E) (shift_term u) (shift_term s) (shift_term e))) as H.
 unfold inst in H;rewrite !inputs_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HI). Defined.
Definition inputs_E G P U K L C t n l E u s e z (HE:derives G (Eq E z)) (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (inputs P U K L C t n l z u s e).
Proof. pose proof (eq_subst G E z (inputs (rename_parameters Datatypes.S P) (shift_term U) (shift_term K) (shift_term L) (shift_term C) (shift_term t) (shift_term n) (shift_term l) (Var 0) (shift_term u) (shift_term s) (shift_term e))) as H.
 unfold inst in H;rewrite !inputs_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HI). Defined.
Definition inputs_t G P U K L C t n l E u s e z (HE:derives G (Eq t z)) (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (inputs P U K L C z n l E u s e).
Proof. pose proof (eq_subst G t z (inputs (rename_parameters Datatypes.S P) (shift_term U) (shift_term K) (shift_term L) (shift_term C) (Var 0) (shift_term n) (shift_term l) (shift_term E) (shift_term u) (shift_term s) (shift_term e))) as H.
 unfold inst in H;rewrite !inputs_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HI). Defined.
Definition inputs_u G P U K L C t n l E u s e z (HE:derives G (Eq u z)) (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (inputs P U K L C t n l E z s e).
Proof. pose proof (eq_subst G u z (inputs (rename_parameters Datatypes.S P) (shift_term U) (shift_term K) (shift_term L) (shift_term C) (shift_term t) (shift_term n) (shift_term l) (shift_term E) (Var 0) (shift_term s) (shift_term e))) as H.
 unfold inst in H;rewrite !inputs_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HI). Defined.
Definition point P U K L C t n l E u s e:=Imp (inputs P U K L C t n l E u s e) (result P K L e s u).
Definition range P C:=Add (Add (raw_bound P) (node_bound P)) C.
Definition at_code P U K L C t:=alls 6 (range P C)
 (point (up_parameters 6 P) (up 6 U) (up 6 K) (up 6 L) (up 6 C) (up 6 t) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P U K L C:=at_code (rename_parameters Datatypes.S P) (shift_term U) (shift_term K) (shift_term L) (shift_term C) (Var 0).
Lemma inputs_bounded P U K L C t n l E u s e : bounded (inputs P U K L C t n l E u s e).
Proof. unfold inputs;apply bounded_and;[apply ArithmeticHereditaryFacts.fact_bounded|].
 apply bounded_and;[apply ArithmeticEnvironmentNodesProgram.fact_bounded|].
 apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
 apply bounded_and;[apply ArithmeticRawReplacementProgram.fact_bounded|].
 apply bounded_and;[unfold reserves;repeat constructor|apply bounded_and;constructor]. Qed.
Lemma at_bounded P U K L C t : bounded (at_code P U K L C t).
Proof. apply alls_bounded,bounded_imp;[apply inputs_bounded|constructor]. Qed.
Lemma point_rename P U K L C t n l E u s e f : rename_formula f (point P U K L C t n l E u s e)=point (rename_parameters f P) (rename_term f U) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f t) (rename_term f n) (rename_term f l) (rename_term f E) (rename_term f u) (rename_term f s) (rename_term f e).
Proof. unfold point;cbn [rename_formula];rewrite inputs_rename,result_rename;reflexivity. Qed.
Lemma at_rename P U K L C t f : rename_formula f (at_code P U K L C t)=at_code (rename_parameters f P) (rename_term f U) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P U K L C t n l E u s e f : subst_formula f (point P U K L C t n l E u s e)=point (subst_parameters f P) (subst_term f U) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f t) (subst_term f n) (subst_term f l) (subst_term f E) (subst_term f u) (subst_term f s) (subst_term f e).
Proof. unfold point;cbn [subst_formula];rewrite inputs_subst,result_subst;reflexivity. Qed.
Lemma at_subst P U K L C t f : subst_formula f (at_code P U K L C t)=at_code (subst_parameters f P) (subst_term f U) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P U K L C t : inst t (property P U K L C)=at_code P U K L C t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P U K L C f : rename_formula (lift_rename f) (property P U K L C)=property (rename_parameters f P) (rename_term f U) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P U K L C : past (property P U K L C)=before (property (rename_parameters Datatypes.S P) (shift_term U) (shift_term K) (shift_term L) (shift_term C)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P U K L C t a (HP:derives G (before (property P U K L C) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P U K L C a).
Proof. pose proof (use_row G _ t a HP HA) as D;rewrite property_inst in D;exact D. Defined.
Definition use_at G P U K L C t n l E u s e (HP:derives G (at_code P U K L C t))
 (HI:derives G (inputs P U K L C t n l E u s e)) : derives G (result P K L e s u).
Proof.
 pose proof (data_scope G P U K L C t n l E u s e HI) as HS.
 pose proof (data_count G P U K L C t n l E u s e HI) as HN.
 pose proof (data_replacement G P U K L C t n l E u s e HI) as HF.
 pose (f:=fun z=>match z with 0=>e|1=>s|2=>u|3=>E|4=>l|_=>n end).
 assert (HB:forall z,z<6->derives G (Le (f z) (range P C))).
 { intros [|[|[|[|[|[|z]]]]]] Hz;try lia;unfold f,range.
 - eapply transitive;[eapply exponent_bound;exact (data_reserves G P U K L C t n l E u s e HI)|apply extend_left].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (node_table P) (Succ (node_bound P)) Context [t;s] 1 HN)|].
   eapply transitive;[apply extend_left|apply extend_right].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;u] 3 HF)|].
   eapply transitive;apply extend_right.
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;u] 1 HF)|].
   eapply transitive;apply extend_right.
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 1 HS)|].
   eapply transitive;apply extend_right.
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;l;E] 0 HS)|].
   eapply transitive;apply extend_right. }
 pose proof (assigned 6 G (range P C) _ f HB HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ H HI).
Defined.
End ArithmeticReplacementCodeSyntax.

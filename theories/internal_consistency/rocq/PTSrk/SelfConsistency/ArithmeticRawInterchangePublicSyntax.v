(** The public beta law constructs the actual target substitution for all ordinary inputs and retains only the completion model. Auxiliary map, lookup and worker tables do not appear in the output formula. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementProgram ArithmeticRawInterchangeInitialization ArithmeticBoundedBlockSubstitution ArithmeticRawBetaCompletion.
Module ArithmeticRawInterchangePublicSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeModelSyntax.ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Lemma universal_subst k : forall A s,subst_formula s (ArithmeticQuantifierBlocks.alls k A)=
 ArithmeticQuantifierBlocks.alls k (subst_formula (lifts k s) A).
Proof. induction k;intros;cbn [ArithmeticQuantifierBlocks.alls subst_formula lifts];rewrite ?IHk;reflexivity. Qed.
Definition introduce_universal k : forall G A,derives (raise_context k G) A->derives G (ArithmeticQuantifierBlocks.alls k A).
Proof.
 induction k;intros G A H.
 - rewrite raise_context_zero in H;exact H.
 - apply all_intro,IHk;rewrite raise_context_next;exact H.
Defined.
Definition parameters Q A R U:=instance Q A R Zero U Zero Zero.
Lemma parameters_rename Q A R U f : ArithmeticRawInterchangeSetup.rename_parameters f (parameters Q A R U)=parameters (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f U).
Proof. unfold parameters;rewrite instance_rename;reflexivity. Qed.
Lemma parameters_subst Q A R U f : ArithmeticRawInterchangeSetup.subst_parameters f (parameters Q A R U)=parameters (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f U).
Proof. unfold parameters;rewrite instance_subst;reflexivity. Qed.
Definition law_point Q A R U n k E D u t s x h w:=let P:=parameters Q A R U in Imp (base_scoped P n k E) ( Imp (source P k u) ( Imp (input P Scope [Succ k;t]) ( Imp (input P Substitute [Zero;u;t;s]) ( Imp (raw P ArithmeticRawReplacementProgram.Map [E;D]) ( Imp (raw P ArithmeticRawReplacementProgram.Replace [n;E;s;x]) ( Imp (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;h]) ( Imp (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;w]) (target P Substitute [Zero;w;h;x])))))))).
Lemma law_point_rename Q A R U n k E D u t s x h w f : rename_formula f (law_point Q A R U n k E D u t s x h w)=law_point (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f U) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f D) (rename_term f u) (rename_term f t) (rename_term f s) (rename_term f x) (rename_term f h) (rename_term f w).
Proof. unfold law_point;cbn [rename_formula];rewrite !base_scoped_rename,!source_rename,!input_rename,!raw_rename,!target_rename,parameters_rename;cbn [map rename_term];rewrite ?lifted_rename;reflexivity. Qed.
Lemma law_point_subst Q A R U n k E D u t s x h w f : subst_formula f (law_point Q A R U n k E D u t s x h w)=law_point (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f U) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f D) (subst_term f u) (subst_term f t) (subst_term f s) (subst_term f x) (subst_term f h) (subst_term f w).
Proof. unfold law_point;cbn [subst_formula];rewrite !base_scoped_subst,!source_subst,!input_subst,!raw_subst,!target_subst,parameters_subst;cbn [map subst_term];rewrite ?lifted_subst;reflexivity. Qed.
Definition law Q A R U:=ArithmeticQuantifierBlocks.alls 10
 (law_point (ArithmeticRawReplacementTotalSetup.up_parameters 10 Q) (up 10 A) (up 10 R) (up 10 U) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma law_rename Q A R U f : rename_formula f (law Q A R U)=law (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f U).
Proof. unfold law;rewrite alls_rename,law_point_rename,ArithmeticRawReplacementTotalSetup.up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma law_subst Q A R U f : subst_formula f (law Q A R U)=law (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f U).
Proof. unfold law;rewrite universal_subst,law_point_subst,ArithmeticRawReplacementTotalSetup.up_parameters_subst,!lifted_up;reflexivity. Qed.
Definition prove_law G Q A R H U J K (HM:derives G (ArithmeticRawInterchangeSetup.conditions (instance Q A R H U J K))) : derives G (law Q A R U).
Proof.
 pose proof (renaming _ _ (fun i=>10+i) HM) as PM;rewrite ArithmeticRawInterchangeSetup.conditions_rename,instance_rename in PM.
 apply introduce_universal;do 8 apply imp_intro.
 eapply (ArithmeticRawBetaCompletion.beta _ (instance (ArithmeticRawReplacementTotalSetup.up_parameters 10 Q) (up 10 A) (up 10 R) (up 10 H) (up 10 U) (up 10 J) (up 10 K)));
[relax PM|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here|apply substitution_capacity].
Defined.
Definition output Q A R U:=And (completion Q U) (law Q A R U).
Lemma output_rename Q A R U f : rename_formula f (output Q A R U)=output (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f U).
Proof. unfold output;cbn [rename_formula];rewrite completion_rename,law_rename;reflexivity. Qed.
Lemma output_subst Q A R U f : subst_formula f (output Q A R U)=output (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f U).
Proof. unfold output;cbn [subst_formula];rewrite completion_subst,law_subst;reflexivity. Qed.
Definition package Q A R:=BEx (cap Q)
 (output (ArithmeticRawReplacementTotalSetup.rename_parameters Datatypes.S Q) (shift_term A) (shift_term R) (Var 0)).
Lemma package_rename Q A R f : rename_formula f (package Q A R)=package (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R).
Proof.
 unfold package,BEx;cbn [rename_formula];rewrite output_rename,ArithmeticRawReplacementTotalSetup.parameters_shift,!rename_shift,cap_rename;reflexivity.
Qed.
Definition introduce G Q A R U (BU:derives G (Le U (cap Q))) (HO:derives G (output Q A R U)) : derives G (package Q A R).
Proof.
 apply (ex_intro _ _ U);unfold inst;cbn [subst_formula];rewrite output_subst,ArithmeticRawReplacementTotalSetup.parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption.
Defined.

Definition eliminate_universal k : forall G A s,
 derives G (subst_formula (ArithmeticBoundedBlockSubstitution.tail k s) (ArithmeticQuantifierBlocks.alls k A))->derives G (subst_formula s A).
Proof.
 induction k;intros G A s HA;[exact HA|].
 cbn [ArithmeticQuantifierBlocks.alls subst_formula] in HA.
 pose proof (all_elim G _ (s k) HA) as D.
 rewrite ArithmeticBoundedBlockSubstitution.body_inst,ArithmeticBoundedBlockSubstitution.tail_cons in D.
 apply IHk;exact D.
Defined.
Definition assign_universal k G A a (HA:derives G (ArithmeticQuantifierBlocks.alls k A)) :
 derives G (subst_formula (assign k a) A).
Proof. apply (eliminate_universal k G A (assign k a));rewrite tail_formula;exact HA. Defined.
Definition use_law G Q A R U n k E D u t s x h w (HP:derives G (law Q A R U))
 (H0:derives G (base_scoped (parameters Q A R U) n k E))
 (H1:derives G (source (parameters Q A R U) k u))
 (H2:derives G (input (parameters Q A R U) Scope [Succ k;t]))
 (H3:derives G (input (parameters Q A R U) Substitute [Zero;u;t;s]))
 (H4:derives G (raw (parameters Q A R U) ArithmeticRawReplacementProgram.Map [E;D]))
 (H5:derives G (raw (parameters Q A R U) ArithmeticRawReplacementProgram.Replace [n;E;s;x]))
 (H6:derives G (raw (parameters Q A R U) ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;h]))
 (H7:derives G (raw (parameters Q A R U) ArithmeticRawReplacementProgram.Replace [n;E;u;w]))
 : derives G (target (parameters Q A R U) Substitute [Zero;w;h;x]).
Proof.
 pose proof (assign_universal 10 G _ (fun z=>match z with 0=>w|1=>h|2=>x|3=>s|4=>t|5=>u|6=>D|7=>E|8=>k|9=>n|_=>Zero end) HP) as H.
 rewrite law_point_subst,ArithmeticRawReplacementTotalSetup.parameters_assign,!assign_up in H;cbn [subst_term] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H H0) H1) H2) H3) H4) H5) H6) H7).
Defined.

End ArithmeticRawInterchangePublicSyntax.

(** A source packet retaining the readback of each raw expression and typing of its normalized value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer.
Module ArithmeticTypedSourceImages.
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
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module T:=ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets.
Import T.
Definition image P n D t T u d i:=And (read P n t d u)
 (And (typing P n D u T) (And (normal P n u) (read P n u i u))).
Definition point P n D t A u T d i a j g v:=And (nat_value P g v)
 (And (image P n D t T u d i) (image P n D A (sort g) T a j)).
Definition pair P n D A B T a i b j g v:=And (nat_value P g v)
 (And (image P n D A (sort g) T a i) (image P n D B (sort g) T b j)).
Definition packet P n D t A:=ArithmeticBoundedQuantifierBlocks.exists_block 8 (bound P)
 (point (up_parameters 8 P) (up 8 n) (up 8 D) (up 8 t) (up 8 A) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma image_rename P n D t T u d i f : rename_formula f (image P n D t T u d i)=image (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f u) (rename_term f d) (rename_term f i).
Proof. unfold image;cbn [rename_formula];rewrite typing_rename,!read_rename,normal_rename;reflexivity. Qed.
Lemma image_subst P n D t T u d i f : subst_formula f (image P n D t T u d i)=image (subst_parameters f P)
 (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f T) (subst_term f u) (subst_term f d) (subst_term f i).
Proof. unfold image;cbn [subst_formula];rewrite typing_subst,!read_subst,normal_subst;reflexivity. Qed.
Lemma point_rename P n D t A u T d i a j g v f : rename_formula f (point P n D t A u T d i a j g v)=
 point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f u)
 (rename_term f T) (rename_term f d) (rename_term f i) (rename_term f a) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold point,nat_value,sort;cbn [rename_formula];rewrite fact_rename,!image_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_subst P n D t A u T d i a j g v f : subst_formula f (point P n D t A u T d i a j g v)=
 point (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f u)
 (subst_term f T) (subst_term f d) (subst_term f i) (subst_term f a) (subst_term f j) (subst_term f g) (subst_term f v).
Proof. unfold point,nat_value;cbn [subst_formula];rewrite fact_subst,!image_subst;reflexivity. Qed.
Lemma packet_rename P n D t A f : rename_formula f (packet P n D t A)=
 packet (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof. unfold packet;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma packet_subst P n D t A f : subst_formula f (packet P n D t A)=
 packet (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof. unfold packet;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.

Lemma image_bounded P n D t T u d i : bounded (image P n D t T u d i).
Proof. unfold image,read,typing,normal;repeat first [apply fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_and]. Qed.
Lemma packet_bounded P n D t A : bounded (packet P n D t A).
Proof. apply exists_bounded;unfold point;apply bounded_and;[apply fact_bounded|apply bounded_and;apply image_bounded]. Qed.
Definition of_body G P n D t T u d i (H:derives G (T.body P n D t T u d i)):derives G (image P n D t T u d i).
Proof. exact (and_right _ _ _ H). Defined.
Definition reading G P n D t T u d i (H:derives G (image P n D t T u d i)):derives G (T.read P n t d u).
Proof. exact (and_left _ _ _ H). Defined.
Definition typed G P n D t T u d i (H:derives G (image P n D t T u d i)):derives G (typing P n D u T).
Proof. exact (and_left _ _ _ (and_right _ _ _ H)). Defined.
Definition normal_value G P n D t T u d i (H:derives G (image P n D t T u d i)):derives G (normal P n u).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition self G P n D t T u d i (H:derives G (image P n D t T u d i)):derives G (T.read P n u i u).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))). Defined.
Definition endpoint G P n D t T u d i (H:derives G (image P n D t T u d i)):derives G (T.body P n D u T u i i).
Proof. pose proof (typed _ _ _ _ _ _ _ _ _ H) as V;pose proof (self _ _ _ _ _ _ _ _ _ H) as Q.
 apply and_intro;[exact V|apply and_intro;[exact Q|exact (and_right _ _ _ H)]]. Defined.
Definition read_at G P n D t T u d i w e (H:derives G (T.read P n t d u)) (K:derives G (T.body P n D w T u e i)):
 derives G (image P n D t T u d i).
Proof. apply and_intro;[exact H|exact (and_right _ _ _ (and_right _ _ _ K))]. Defined.
Definition subject G P n D t A u T d i a j g v (H:derives G (point P n D t A u T d i a j g v)):derives G (image P n D t T u d i).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition classifier G P n D t A u T d i a j g v (H:derives G (point P n D t A u T d i a j g v)):derives G (image P n D A (sort g) T a j).
Proof. do 2 eapply and_right;exact H. Defined.
Definition pack G P n D t A u T d i a j g v (H:derives G (point P n D t A u T d i a j g v)) : derives G (packet P n D t A).
Proof.
 pose proof (subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as X;pose proof (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Y.
 pose proof (reading _ _ _ _ _ _ _ _ _ X) as RD;pose proof (self _ _ _ _ _ _ _ _ _ X) as ID.
 pose proof (reading _ _ _ _ _ _ _ _ _ Y) as RA;pose proof (self _ _ _ _ _ _ _ _ _ Y) as IA.
 pose proof (and_left _ _ _ H) as NV.
 eapply (ArithmeticWitnessAssignments.witnesses _ 8 _ _ (fun z=>match z with 0=>v|1=>g|2=>j|3=>a|4=>i|5=>d|6=>T|_=>u end)).
 - intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try lia.
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 NV)|apply extend_left].
   + eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 NV)|apply extend_left].
   + exact (read_bound _ _ _ _ _ _ 2 IA).
   + exact (read_bound _ _ _ _ _ _ 2 RA).
   + exact (read_bound _ _ _ _ _ _ 2 ID).
   + exact (read_bound _ _ _ _ _ _ 2 RD).
   + exact (read_bound _ _ _ _ _ _ 3 RA).
   + exact (read_bound _ _ _ _ _ _ 3 RD).
 - rewrite point_subst,parameters_assign,!assign_up;exact H.
Defined.
Definition reclassify G P n D t A B u d i (E:derives G (Eq A B)) (X:derives G (image P n D t A u d i)) : derives G (image P n D t B u d i).
Proof.
 pose proof (eq_subst G A B (image (rename_parameters S P) (shift_term n) (shift_term D) (shift_term t) (Var 0) (shift_term u) (shift_term d) (shift_term i))) as J.
 unfold inst in J;rewrite !image_subst,!parameters_inst,!instantiate_shift_term in J;exact (J E X).
Defined.
Definition retype G P n D t A B u d i (E:derives G (Eq A B)) (H:derives G (image P n D t A u d i)):derives G (image P n D t B u d i).
Proof. exact (reclassify _ _ _ _ _ _ _ _ _ _ E H). Defined.
Definition sorted G P n D t g u T d i a j h v (M:derives G (conditions P)) (N:derives G (normal P n (sort g)))
 (H:derives G (point P n D t (sort g) u T d i a j h v)) : derives G (image P n D t (sort g) u d i).
Proof.
 eapply reclassify;[apply symmetry|eapply subject;exact H]. eapply (ArithmeticNormalReadIdentity.readback_identity _ true);
 [exact (normal_model G P M)|exact N|eapply reading;eapply classifier;exact H].
Defined.
Theorem convert G P n D t A B u T U d i a j h hv s e r k g v (M:derives G (conditions P))
 (X:derives G (point P n D t A u T d i a j h hv)) (Y:derives G (pair P n D A B U s e r k g v)) :
 derives G (point P n D t B u U d i r k g v).
Proof.
 apply and_intro;[eapply and_left;exact Y|apply and_intro;[|do 2 eapply and_right;exact Y]].
 eapply reclassify;[|eapply subject;exact X]. eapply unique;[exact M|eapply reading;eapply classifier;exact X|eapply reading;eapply and_left;eapply and_right;exact Y].
Qed.

Definition image_up G P Q n D t T u d i (M:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (H:derives G (image P n D t T u d i)):derives G (image Q n D t T u d i).
Proof. eapply read_at;[exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ M (reading _ _ _ _ _ _ _ _ _ H))|
 exact (ArithmeticTypedSourceTransfer.body_up _ _ _ _ _ _ _ _ _ _ M (endpoint _ _ _ _ _ _ _ _ _ H))]. Defined.
Definition project G P n D t A u T d i a j g v (H:derives G (T.point P n D t A u T d i a j g v)):
 derives G (point P n D t A u T d i a j g v).
Proof. apply and_intro;[exact (and_left _ _ _ H)|apply and_intro];eapply of_body;[eapply T.subject;exact H|eapply T.classifier;exact H]. Defined.
End ArithmeticTypedSourceImages.
Print Assumptions ArithmeticTypedSourceImages.pack.
Print Assumptions ArithmeticTypedSourceImages.convert.

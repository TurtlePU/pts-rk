(** Source normalization data for the joint typed worker. Both the subject and its source classifier are read using actual coded certificates. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
Module ArithmeticTypedSourcePackets.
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
Definition read P n t d u:=ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;t;d;u].
Definition nat_value P g v:=fact (syntax_table P) (Succ (syntax_bound P)) Natural [g;v].
Definition sort g:=unary TSort g.
Definition body P n D t T u d i:=And (typing P n D t T) (And (read P n t d u)
 (And (typing P n D u T) (And (normal P n u) (read P n u i u)))).
Definition point P n D t A u T d i a j g v:=And (nat_value P g v)
 (And (body P n D t T u d i) (body P n D A (sort g) T a j)).
Definition bound P:=Add (normal_bound P) (syntax_bound P).
Definition packet P n D t A:=ArithmeticBoundedQuantifierBlocks.exists_block 8 (bound P)
 (point (up_parameters 8 P) (up 8 n) (up 8 D) (up 8 t) (up 8 A) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition sorted_pair P n D A B T a i b j g v:=And (nat_value P g v)
 (And (body P n D A (sort g) T a i) (body P n D B (sort g) T b j)).
Lemma read_rename P n t d u f : rename_formula f (read P n t d u)=
 read (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold read;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma read_subst P n t d u f : subst_formula f (read P n t d u)=
 read (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold read,ArithmeticNormalizedFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma body_rename P n D t T u d i f : rename_formula f (body P n D t T u d i)=body (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f u) (rename_term f d) (rename_term f i).
Proof. unfold body;cbn [rename_formula];rewrite !typing_rename,!read_rename,normal_rename;reflexivity. Qed.
Lemma body_subst P n D t T u d i f : subst_formula f (body P n D t T u d i)=body (subst_parameters f P)
 (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f T) (subst_term f u) (subst_term f d) (subst_term f i).
Proof. unfold body;cbn [subst_formula];rewrite !typing_subst,!read_subst,normal_subst;reflexivity. Qed.
Lemma point_rename P n D t A u T d i a j g v f : rename_formula f (point P n D t A u T d i a j g v)=
 point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f u)
 (rename_term f T) (rename_term f d) (rename_term f i) (rename_term f a) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold point,nat_value,sort;cbn [rename_formula];rewrite fact_rename,!body_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_subst P n D t A u T d i a j g v f : subst_formula f (point P n D t A u T d i a j g v)=
 point (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f u)
 (subst_term f T) (subst_term f d) (subst_term f i) (subst_term f a) (subst_term f j) (subst_term f g) (subst_term f v).
Proof. unfold point,nat_value;cbn [subst_formula];rewrite fact_subst,!body_subst;reflexivity. Qed.
Lemma packet_rename P n D t A f : rename_formula f (packet P n D t A)=
 packet (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof. unfold packet;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma packet_subst P n D t A f : subst_formula f (packet P n D t A)=
 packet (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof. unfold packet;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma packet_bounded P n D t A : bounded (packet P n D t A).
Proof. apply exists_bounded;unfold point,body,nat_value,read,typing,normal;repeat first [apply fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_and]. Qed.
Definition raw_typed G P n D t T u d i (H:derives G (body P n D t T u d i)):derives G (typing P n D t T).
Proof. eapply and_left;exact H. Defined.
Definition raw_read G P n D t T u d i (H:derives G (body P n D t T u d i)):derives G (read P n t d u).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition normal_typed G P n D t T u d i (H:derives G (body P n D t T u d i)):derives G (typing P n D u T).
Proof. eapply and_left;do 2 eapply and_right;exact H. Defined.
Definition normal_value G P n D t T u d i (H:derives G (body P n D t T u d i)):derives G (normal P n u).
Proof. eapply and_left;do 3 eapply and_right;exact H. Defined.
Definition self_read G P n D t T u d i (H:derives G (body P n D t T u d i)):derives G (read P n u i u).
Proof. do 4 eapply and_right;exact H. Defined.
Definition subject G P n D t A u T d i a j g v (H:derives G (point P n D t A u T d i a j g v)) : derives G (body P n D t T u d i).
Proof. eapply and_left;eapply and_right;exact H. Defined.
Definition classifier G P n D t A u T d i a j g v (H:derives G (point P n D t A u T d i a j g v)) : derives G (body P n D A (sort g) T a j).
Proof. do 2 eapply and_right;exact H. Defined.
Definition read_bound G P n t d u j (H:derives G (read P n t d u)):derives G (Le (nth j [n;t;d;u] Zero) (bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;u] j H)|apply extend_right]. Defined.
Definition pack G P n D t A u T d i a j g v (H:derives G (point P n D t A u T d i a j g v)) : derives G (packet P n D t A).
Proof.
 pose proof (subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as X;pose proof (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Y.
 pose proof (raw_read _ _ _ _ _ _ _ _ _ X) as RD;pose proof (self_read _ _ _ _ _ _ _ _ _ X) as ID.
 pose proof (raw_read _ _ _ _ _ _ _ _ _ Y) as RA;pose proof (self_read _ _ _ _ _ _ _ _ _ Y) as IA.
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
Definition unique G P n t d a u v (M:derives G (conditions P)) (X:derives G (read P n t d u)) (Y:derives G (read P n t a v)) : derives G (Eq u v).
Proof. eapply (ArithmeticReadbackFunctionality.readback_unique _ true);[exact (original_model G P M)|exact (normal_model G P M)|exact X|exact Y]. Defined.
Definition reclassify G P n D t A B u d i (E:derives G (Eq A B)) (X:derives G (body P n D t A u d i)) : derives G (body P n D t B u d i).
Proof.
 pose proof (eq_subst G A B (body (rename_parameters S P) (shift_term n) (shift_term D) (shift_term t) (Var 0) (shift_term u) (shift_term d) (shift_term i))) as J.
 unfold inst in J;rewrite !body_subst,!parameters_inst,!instantiate_shift_term in J;exact (J E X).
Defined.
Definition sorted G P n D t g u T d i a j h v (M:derives G (conditions P)) (N:derives G (normal P n (sort g)))
 (H:derives G (point P n D t (sort g) u T d i a j h v)) : derives G (body P n D t (sort g) u d i).
Proof.
 eapply reclassify;[apply symmetry|eapply subject;exact H]. eapply (ArithmeticNormalReadIdentity.readback_identity _ true);
 [exact (normal_model G P M)|exact N|eapply raw_read;eapply classifier;exact H].
Defined.
Theorem convert G P n D t A B u T U d i a j h hv s e r k g v (M:derives G (conditions P))
 (X:derives G (point P n D t A u T d i a j h hv)) (Y:derives G (sorted_pair P n D A B U s e r k g v)) :
 derives G (point P n D t B u U d i r k g v).
Proof.
 apply and_intro;[eapply and_left;exact Y|apply and_intro;[|do 2 eapply and_right;exact Y]].
 eapply reclassify;[|eapply subject;exact X]. eapply unique;[exact M|eapply raw_read;eapply classifier;exact X|eapply raw_read;eapply and_left;eapply and_right;exact Y].
Qed.
End ArithmeticTypedSourcePackets.
Print Assumptions ArithmeticTypedSourcePackets.pack.
Print Assumptions ArithmeticTypedSourcePackets.convert.

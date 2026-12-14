(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
Module ArithmeticJointReadbackData.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Definition read P op n t c v s:=ArithmeticReadbackSupportAssembly.evidence (mass_resource P) (mass_table P) (normal_bound P) (normal_table P) op n t c v s.
Lemma read_rename P op n t c v s f : rename_formula f (read P op n t c v s)=read (rename_parameters f P) op (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v) (rename_term f s).
Proof. unfold read;rewrite ArithmeticReadbackSupportAssembly.evidence_rename;reflexivity. Qed.
Lemma read_subst P op n t c v s f : subst_formula f (read P op n t c v s)=read (subst_parameters f P) op (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v) (subst_term f s).
Proof. unfold read;rewrite ArithmeticReadbackSupportAssembly.evidence_subst;reflexivity. Qed.
Lemma read_bounded P op n t c v s : bounded (read P op n t c v s).
Proof. apply ArithmeticReadbackSupportAssembly.evidence_bounded. Qed.
Definition scope P n t:=fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t].
Lemma scope_rename P n t f : rename_formula f (scope P n t)=scope (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold scope;rewrite fact_rename;reflexivity. Qed.
Lemma scope_subst P n t f : subst_formula f (scope P n t)=scope (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold scope;rewrite fact_subst;reflexivity. Qed.
Lemma scope_bounded P n t : bounded (scope P n t).
Proof. apply fact_bounded. Qed.
Definition scoped P n k E:=ArithmeticHereditaryFacts.fact (map_table P) (Succ (map_bound P)) ArithmeticHereditaryProgram.EnvScope [n;k;E].
Lemma scoped_rename P n k E f : rename_formula f (scoped P n k E)=scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold scoped;unfold ArithmeticHereditaryFacts.fact;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_subst P n k E f : subst_formula f (scoped P n k E)=scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold scoped;unfold ArithmeticHereditaryFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_bounded P n k E : bounded (scoped P n k E).
Proof. apply fact_bounded. Qed.
Definition raw P n E t x:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (map_bound P)) ArithmeticRawReplacementProgram.Replace [n;E;t;x].
Lemma raw_rename P n E t x f : rename_formula f (raw P n E t x)=raw (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f x).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma raw_subst P n E t x f : subst_formula f (raw P n E t x)=raw (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f x).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_subst;reflexivity. Qed.
Lemma raw_bounded P n E t x : bounded (raw P n E t x).
Proof. apply ArithmeticRawReplacementProgram.fact_bounded. Qed.
Definition counted P a t:=ArithmeticBoundedTermNodes.entry (count_bound P) (count_table P) (Exp a) t.
Lemma counted_rename P a t f : rename_formula f (counted P a t)=counted (rename_parameters f P) (rename_term f a) (rename_term f t).
Proof. unfold counted;rewrite ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma counted_subst P a t f : subst_formula f (counted P a t)=counted (subst_parameters f P) (subst_term f a) (subst_term f t).
Proof. unfold counted;rewrite ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Lemma counted_bounded P a t : bounded (counted P a t).
Proof. apply ArithmeticBoundedTermNodes.entry_bounded. Qed.
Definition listed P a E:=ArithmeticEnvironmentNodesProgram.fact (list_bound P) (list_table P) (Exp a) E.
Lemma listed_rename P a E f : rename_formula f (listed P a E)=listed (rename_parameters f P) (rename_term f a) (rename_term f E).
Proof. unfold listed;rewrite ArithmeticEnvironmentNodesProgram.fact_rename;reflexivity. Qed.
Lemma listed_subst P a E f : subst_formula f (listed P a E)=listed (subst_parameters f P) (subst_term f a) (subst_term f E).
Proof. unfold listed;rewrite ArithmeticEnvironmentNodesProgram.fact_subst;reflexivity. Qed.
Lemma listed_bounded P a E : bounded (listed P a E).
Proof. apply ArithmeticEnvironmentNodesProgram.fact_bounded. Qed.
Definition environment P n k E F l:=ArithmeticReadbackSupportSyntax.environment (mass_resource P) (mass_table P) (normal_bound P) (normal_table P) (map_bound P) (map_table P) n k E F (Exp l).
Lemma environment_rename P n k E F l f : rename_formula f (environment P n k E F l)=environment (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f l).
Proof. unfold environment;rewrite ArithmeticReadbackSupportSyntax.environment_rename;reflexivity. Qed.
Lemma environment_subst P n k E F l f : subst_formula f (environment P n k E F l)=environment (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f l).
Proof. unfold environment;rewrite ArithmeticReadbackSupportSyntax.environment_subst;reflexivity. Qed.
Lemma environment_bounded P n k E F l : bounded (environment P n k E F l).
Proof. apply ArithmeticReadbackSupportSyntax.environment_bounded. Qed.
Definition source P op xs:=ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) (ArithmeticWorkerWorkProgram.original op) xs.
Lemma source_rename P op xs f : rename_formula f (source P op xs)=source (rename_parameters f P) op (map (rename_term f) xs).
Proof. unfold source;unfold ArithmeticHereditaryFacts.fact;rewrite fact_rename;reflexivity. Qed.
Lemma source_subst P op xs f : subst_formula f (source P op xs)=source (subst_parameters f P) op (map (subst_term f) xs).
Proof. unfold source;unfold ArithmeticHereditaryFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma source_bounded P op xs : bounded (source P op xs).
Proof. apply fact_bounded. Qed.
Definition worked P op xs w:=ArithmeticWorkerWorkFacts.fact (work_table P) (Succ (work_bound P)) op xs w.
Lemma worked_rename P op xs w f : rename_formula f (worked P op xs w)=worked (rename_parameters f P) op (map (rename_term f) xs) (rename_term f w).
Proof. unfold worked;rewrite ArithmeticWorkerWorkFacts.fact_rename;reflexivity. Qed.
Lemma worked_subst P op xs w f : subst_formula f (worked P op xs w)=worked (subst_parameters f P) op (map (subst_term f) xs) (subst_term f w).
Proof. unfold worked;rewrite ArithmeticWorkerWorkFacts.fact_subst;reflexivity. Qed.
Lemma worked_bounded P op xs w : bounded (worked P op xs w).
Proof. apply ArithmeticWorkerWorkFacts.fact_bounded. Qed.
Definition result P n t v b:=ArithmeticReadbackSupportSyntax.certificate (mass_resource P) (mass_table P) (normal_bound P) (normal_table P) n t v b.
Lemma result_rename P n t v b f : rename_formula f (result P n t v b)=result (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f b).
Proof. unfold result;rewrite ArithmeticReadbackSupportSyntax.certificate_rename;reflexivity. Qed.
Lemma result_subst P n t v b f : subst_formula f (result P n t v b)=result (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f b).
Proof. unfold result;rewrite ArithmeticReadbackSupportSyntax.certificate_subst;reflexivity. Qed.
Lemma result_bounded P n t v b : bounded (result P n t v b).
Proof. apply ArithmeticReadbackSupportSyntax.certificate_bounded. Qed.
Definition common P l w s a e n k:=And (Le (ArithmeticTreeCodes.numeral 8) l) (And (Le s (Exp l)) (And (Le (Mul l (degree w)) (mass_resource P)) (And (Le (Succ Zero) a) (And (Le (Succ (source_bound P)) (Exp a)) (And (Le (ArithmeticNumericEnvelopes.ambient (Add (source_bound P) (context_limit P))) e) (And (ArithmeticReadbackRawReserve.reserve (Succ Zero) a (bound l w s) (count_log P)) (And (ArithmeticReadbackRawReserve.reserve (rate P) (Succ e) (bound l w s) (code_log P)) (And (Le (Add n (Mul (bound l w s) (nodes P))) (context_limit P)) (And (Le (Add k (Mul (bound l w s) (nodes P))) (context_limit P)) (Eq Zero Zero)))))))))).
Lemma common_rename P l w s a e n k f : rename_formula f (common P l w s a e n k)=common (rename_parameters f P) (rename_term f l) (rename_term f w) (rename_term f s) (rename_term f a) (rename_term f e) (rename_term f n) (rename_term f k).
Proof. unfold common;cbn [rename_formula];
 try rewrite ArithmeticReadbackRawReserve.reserve_rename,bound_rename;
 try rewrite ArithmeticReadbackRawReserve.reserve_rename,bound_rename;
 try rewrite bound_rename,nodes_rename;
 try rewrite bound_rename,nodes_rename;
reflexivity. Qed.
Lemma common_subst P l w s a e n k f : subst_formula f (common P l w s a e n k)=common (subst_parameters f P) (subst_term f l) (subst_term f w) (subst_term f s) (subst_term f a) (subst_term f e) (subst_term f n) (subst_term f k).
Proof. unfold common;cbn [subst_formula];
 try rewrite ArithmeticReadbackRawReserve.reserve_subst,bound_subst;
 try rewrite ArithmeticReadbackRawReserve.reserve_subst,bound_subst;
 try rewrite bound_subst,nodes_subst;
 try rewrite bound_subst,nodes_subst;
reflexivity. Qed.
Definition common_log_floor G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (ArithmeticTreeCodes.numeral 8) l).
Proof. exact (and_left _ _ _ HI). Defined.
Definition common_mass_ceiling G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le s (Exp l)).
Proof. apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_mass_resource_bound G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (Mul l (degree w)) (mass_resource P)).
Proof. apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_count_floor G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (Succ Zero) a).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_source_count G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (Succ (source_bound P)) (Exp a)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_source_envelope G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (ArithmeticNumericEnvelopes.ambient (Add (source_bound P) (context_limit P))) e).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_count_reserve G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a (bound l w s) (count_log P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_code_reserve G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (ArithmeticReadbackRawReserve.reserve (rate P) (Succ e) (bound l w s) (code_log P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_target_context G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (Add n (Mul (bound l w s) (nodes P))) (context_limit P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common_input_context G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le (Add k (Mul (bound l w s) (nodes P))) (context_limit P)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Lemma common_bounded P l w s a e n k : bounded (common P l w s a e n k).
Proof. repeat (apply bounded_and;[constructor|]);constructor. Qed.
Definition replacement P normal r n k E F t c N x v w l s a e:=And (common P l w s a e n k) (And (read P (ArithmeticReadbackFunctionSyntax.op normal) k t c N s) (And (source P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v]) (And (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v] w) (And (environment P n k E F l) (And (scoped P n k E) (And (scoped P n k F) (And (raw P n E t x) (And (scope P k t) (And (scope P n x) (And (counted P a t) (And (counted P a x) (And (listed P a E) (And (listed P a F) (And (ArithmeticPairEnvelope.envelope e E) (And (ArithmeticPairEnvelope.envelope e t) (And (ArithmeticPairEnvelope.envelope e x) (Eq Zero Zero))))))))))))))))).
Lemma replacement_rename P normal r n k E F t c N x v w l s a e f : rename_formula f (replacement P normal r n k E F t c N x v w l s a e)=replacement (rename_parameters f P) normal (rename_term f r) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f t) (rename_term f c) (rename_term f N) (rename_term f x) (rename_term f v) (rename_term f w) (rename_term f l) (rename_term f s) (rename_term f a) (rename_term f e).
Proof. unfold replacement;cbn [rename_formula];
 try rewrite common_rename;
 try rewrite read_rename;
 try rewrite source_rename;
 try rewrite worked_rename;
 try rewrite environment_rename;
 try rewrite scoped_rename;
 try rewrite scoped_rename;
 try rewrite raw_rename;
 try rewrite scope_rename;
 try rewrite scope_rename;
 try rewrite counted_rename;
 try rewrite counted_rename;
 try rewrite listed_rename;
 try rewrite listed_rename;
unfold ArithmeticPairEnvelope.envelope;cbn [rename_formula];reflexivity. Qed.
Lemma replacement_subst P normal r n k E F t c N x v w l s a e f : subst_formula f (replacement P normal r n k E F t c N x v w l s a e)=replacement (subst_parameters f P) normal (subst_term f r) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f t) (subst_term f c) (subst_term f N) (subst_term f x) (subst_term f v) (subst_term f w) (subst_term f l) (subst_term f s) (subst_term f a) (subst_term f e).
Proof. unfold replacement;cbn [subst_formula];
 try rewrite common_subst;
 try rewrite read_subst;
 try rewrite source_subst;
 try rewrite worked_subst;
 try rewrite environment_subst;
 try rewrite scoped_subst;
 try rewrite scoped_subst;
 try rewrite raw_subst;
 try rewrite scope_subst;
 try rewrite scope_subst;
 try rewrite counted_subst;
 try rewrite counted_subst;
 try rewrite listed_subst;
 try rewrite listed_subst;
unfold ArithmeticPairEnvelope.envelope;cbn [subst_formula];reflexivity. Qed.
Definition replacement_resources G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (common P l w s a e n k).
Proof. exact (and_left _ _ _ HI). Defined.
Definition replacement_read G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (read P (ArithmeticReadbackFunctionSyntax.op normal) k t c N s).
Proof. apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_source G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (source P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v]).
Proof. apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_work G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v] w).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_environment G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (environment P n k E F l).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_raw_scope G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (scoped P n k E).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_normal_scope G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (scoped P n k F).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_raw G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (raw P n E t x).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_input_scope G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (scope P k t).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_output_scope G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (scope P n x).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_input_count G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (counted P a t).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_output_count G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (counted P a x).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_raw_list G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (listed P a E).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_normal_list G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (listed P a F).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_environment_code G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (ArithmeticPairEnvelope.envelope e E).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_input_code G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (ArithmeticPairEnvelope.envelope e t).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replacement_output_code G P normal r n k E F t c N x v w l s a e (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (ArithmeticPairEnvelope.envelope e x).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Lemma replacement_bounded P normal r n k E F t c N x v w l s a e : bounded (replacement P normal r n k E F t c N x v w l s a e).
Proof. unfold replacement;repeat (apply bounded_and;[first [apply common_bounded|apply read_bounded|apply source_bounded|apply worked_bounded|apply environment_bounded|apply scoped_bounded|apply raw_bounded|apply scope_bounded|apply counted_bounded|apply listed_bounded|constructor]|]);constructor. Qed.
Definition application P r n f c F u d U v w l s q a e:=And (common P l w s a e n n) (And (read P ArithmeticNormalizedProgram.ReadN n f c F s) (And (read P ArithmeticNormalizedProgram.ReadN n u d U q) (And (Le q (Exp l)) (And (source P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v]) (And (worked P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] w) (And (scope P n (binary TApp f u)) (And (counted P a (binary TApp f u)) (And (ArithmeticPairEnvelope.envelope e (binary TApp f u)) (Eq Zero Zero))))))))).
Lemma application_rename P r n f c F u d U v w l s q a e rho : rename_formula rho (application P r n f c F u d U v w l s q a e)=application (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho c) (rename_term rho F) (rename_term rho u) (rename_term rho d) (rename_term rho U) (rename_term rho v) (rename_term rho w) (rename_term rho l) (rename_term rho s) (rename_term rho q) (rename_term rho a) (rename_term rho e).
Proof. unfold application;cbn [rename_formula];
 try rewrite common_rename;
 try rewrite read_rename;
 try rewrite read_rename;
 try rewrite source_rename;
 try rewrite worked_rename;
 try rewrite scope_rename;
 try rewrite counted_rename;
unfold ArithmeticPairEnvelope.envelope;cbn [rename_formula];rewrite !binary_rename;reflexivity. Qed.
Lemma application_subst P r n f c F u d U v w l s q a e rho : subst_formula rho (application P r n f c F u d U v w l s q a e)=application (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho f) (subst_term rho c) (subst_term rho F) (subst_term rho u) (subst_term rho d) (subst_term rho U) (subst_term rho v) (subst_term rho w) (subst_term rho l) (subst_term rho s) (subst_term rho q) (subst_term rho a) (subst_term rho e).
Proof. unfold application;cbn [subst_formula];
 try rewrite common_subst;
 try rewrite read_subst;
 try rewrite read_subst;
 try rewrite source_subst;
 try rewrite worked_subst;
 try rewrite scope_subst;
 try rewrite counted_subst;
unfold ArithmeticPairEnvelope.envelope;cbn [subst_formula];reflexivity. Qed.
Definition application_resources G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (common P l w s a e n n).
Proof. exact (and_left _ _ _ HI). Defined.
Definition application_function G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (read P ArithmeticNormalizedProgram.ReadN n f c F s).
Proof. apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_argument G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (read P ArithmeticNormalizedProgram.ReadN n u d U q).
Proof. apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_argument_mass G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (Le q (Exp l)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_source G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (source P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v]).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_work G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] w).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_scope G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (scope P n (binary TApp f u)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_count G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (counted P a (binary TApp f u)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition application_code G P r n f c F u d U v w l s q a e (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (ArithmeticPairEnvelope.envelope e (binary TApp f u)).
Proof. apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Lemma application_bounded P r n f c F u d U v w l s q a e : bounded (application P r n f c F u d U v w l s q a e).
Proof. unfold application;repeat (apply bounded_and;[first [apply common_bounded|apply read_bounded|apply source_bounded|apply worked_bounded|apply scope_bounded|apply counted_bounded|constructor]|]);constructor. Qed.
End ArithmeticJointReadbackData.

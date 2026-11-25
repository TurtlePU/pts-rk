(** Match the internally constructed complete spine with the actual checker subject and classifier. No bound on the terminal subject code is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryFunctionality
 ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticFusedIdentityLimit
 ArithmeticRawSingleSubstitution ArithmeticSubstitutionModelRecovery ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier
 ArithmeticNormalEnvironmentBounds ArithmeticTermTowerBounds ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticScopeCarrier ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticJointApplicationBounds ArithmeticFusedZeroReplaySyntax
 ArithmeticFusedZeroReplay ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticWorkerBodyAtomicSubstitution
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySiblingOrigin ArithmeticOriginalModelExistence
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodySpineOrigin ArithmeticHereditaryFunctionSubstitution ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant ArithmeticWorkerBodySpineTrace ArithmeticWorkerBodyRows ArithmeticProductComparison ArithmeticWorkerBodySpineStep ArithmeticWorkerBodyAtomicApplication ArithmeticWorkerBodyFunctionalArgument ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyPairPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors ArithmeticExponentLaws ArithmeticNormalConstructors ArithmeticNormalCallBounds ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticBoundedBlockSubstitution ArithmeticBoundedBlockWitnesses ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticTreeCodes ArithmeticContextInsertionSyntax ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticNumeralDeductions.

Module ArithmeticWorkerBodySpineObservation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.

Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Local Ltac select p:=ArithmeticWorkerBodyRankOneResult.select_from p.
Local Ltac pair_bounds:=first [assumption|apply reflexive|apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[pair_bounds|pair_bounds]].

Import ArithmeticWorkerBodyFunctionalRoom.ArithmeticWorkerBodyFunctionalRoom ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.

Import ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.

Import ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticWorkerBodySpineStep.ArithmeticWorkerBodySpineStep
 ArithmeticWorkerBodyWeakField.ArithmeticWorkerBodyWeakField.

Import ArithmeticWorkerBodySpineTrace.ArithmeticWorkerBodySpineTrace.
Local Abbreviation ren g:= (map_inputs (rename_term g)).
Local Abbreviation sub g:= (map_inputs (subst_term g)).

Import ArithmeticWorkerBodySpineOrigin.ArithmeticWorkerBodySpineOrigin.
Definition push_fact N n U E:=ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;U;E].
Definition agree G N r n E t U x v (M:derives G (conditions N)) (push:derives G (push_fact N n U E))
 (RR:derives G (replaced N r n E t x)) (SF:derives G (observed N r n t U v)):derives G (Eq x v).
Proof.
 pose (F:=ArithmeticWorkerBodySiblingOrigin.frame N).
 pose proof (ArithmeticWorkerBodySiblingOrigin.functional G N M) as MF.
 assert (A:derives G (replaced N r (Add Zero n) E t x)).
 { eapply ArithmeticFactTransport.transport;[|exact RR]. split;[apply eq_reflexivity|split;[apply symmetry,ArithmeticAdditionOrder.left_zero|]].
   repeat (split;[apply eq_reflexivity|]);exact tt. }
 pose proof (ArithmeticHereditaryFunctionality.property_of G F ArithmeticHereditaryProgram.Replace [r;Add Zero n;E;t;x] MF A) as H.
 rewrite ArithmeticHereditaryFunctionSyntax.property_inst in H.
 exact (ArithmeticHereditaryFunctionSubstitution.substitution_value G F r Zero n t U x E v MF push
 (ArithmeticHereditaryFunctionInvariant.replace_extract G F (worker_table N) r (Add Zero n) E t x (and_left _ _ _ H) A) SF).
Defined.
Definition read_value G N w r n E p U v (M:derives G (conditions N)) (P:derives G (push_fact N n U E))
 (SF:derives G (observed N (Succ r) n p U v)) (H:derives G (state N w r n E p)):derives G (Le v w).
Proof.
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 unfold push_fact in P;pose proof (renaming _ _ S P) as PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP.
 pose proof (renaming _ _ S SF) as PS;rewrite observed_rename in PS.
 eapply ex_elim;[exact H|];unfold shift_formula;cbn [rename_formula].
 match goal with |-derives (?K::?C) _=>pose proof (and_left _ _ _ (here C K)) as B;
 pose proof (and_left _ _ _ (and_right _ _ _ (here C K))) as R end.
 eapply left_equality;[eapply (agree _ (rename_parameters S N) (Succ (shift_term r)) (shift_term n) (shift_term E) (shift_term p) (shift_term U));
 [relax PM|relax PP|exact R|relax PS]|exact B].
Defined.
Definition fields P z j p w c k:=And (range P z j) (And (seed P z) (And (plan P z j) (And (entry P j p w)
 (And (Le k z) (And (scoped (kernel P) (Succ (depth P)) k) (And (shift (kernel P) c k) (seen true (kernel P) (depth P) c))))))).
Lemma seed_rename P z g:rename_formula g (seed P z)=seed (ren g P) (rename_term g z).
Proof. unfold seed,seen;cbn [rename_formula];rewrite bounded_digit_rename,id_rename,fact_rename;reflexivity. Qed.
Lemma fields_rename P z j p w c k g:rename_formula g (fields P z j p w c k)=fields (ren g P) (rename_term g z) (rename_term g j)
 (rename_term g p) (rename_term g w) (rename_term g c) (rename_term g k).
Proof. unfold fields,scoped,shift,seen;cbn [rename_formula];rewrite range_rename,seed_rename,plan_rename,entry_rename,!fact_rename;reflexivity. Qed.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition matched G P z j p w c k D annotation x A (H:derives G (fields P z j p w c k))
 (packet:derives G (ArithmeticFusedWorkerStep.value (kernel P) (Succ (rank P)) (depth P) D annotation p k (actual P) x A)):
 derives G (And (Le x w) (Eq c A)).
Proof.
 assert (R:derives G (range P z j)) by (select H).
 assert (S0:derives G (setup P)) by (select R).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 assert (Z:derives G (seed P z)) by (select H).
 pose proof (reserve_at _ P Zero z S0 (start_digit _ _ _ _ R) (within _ P z j Zero R (zero _ _))) as room.
 pose proof (ArithmeticWorkerBodyAtomicPrice.price _ (kernel P) z room) as reserve_room.
 assert (nL:derives G (Le (depth P) (large z))) by (apply current;select Z).
 assert (uL:derives G (Le (actual P) (large z))) by (apply current;select Z).
 assert (eL:derives G (Le (environment P) (large z))) by (apply ArithmeticWorkerBodyFunctionalRoom.environment;select Z).
 assert (push0:derives G (push_fact (kernel P) (depth P) (actual P) (environment P))).
 { eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ M)|select S0|fit G (kernel P) z room]. }
 assert (class:derives G (ArithmeticWorkerBodyWeakField.data (kernel P) z (Succ (rank P)) (depth P) k (actual P) c (prefix_identity P))).
 { unfold ArithmeticWorkerBodyWeakField.data;apply and_intro;[exact M|apply and_intro;[exact reserve_room|]].
   repeat first [select S0|select Z|select H|apply and_intro]. }
 apply and_intro.
 - eapply (read_value _ (kernel P) w (rank P) (depth P) (environment P) p (actual P));[exact M|exact push0|eapply and_left;exact packet|].
   eapply (at_observation _ P z j);[exact R|exact Z|select H|select H].
 - eapply (agree _ (kernel P) (Succ (rank P)) (depth P) (environment P) k (actual P));[exact M|exact push0| |eapply and_left;eapply and_right;exact packet].
   exact (ArithmeticWorkerBodyWeakField.weak _ _ _ _ _ _ _ _ _ class).
Defined.
Definition generated G P z j p w c k D annotation B F A (H:derives G (fields P z j p w c k))
 (packet:derives G (ArithmeticFusedWorkerStep.completed (kernel P) B (Succ (rank P)) (depth P) D annotation p k (actual P)))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table (kernel P)) (Succ (worker_bound (kernel P))) ArithmeticHereditaryProgram.Apply
 [Succ (Succ (rank P));depth P;binary TLam annotation p;actual P;F])) (type:derives G (typing (kernel P) (depth P) D F A)):
 derives G (And (Le F w) (Eq c A)).
Proof.
 assert (R:derives G (range P z j)) by (select H).
 assert (S0:derives G (setup P)) by (select R).
 assert (M:derives G (conditions (kernel P))) by (select S0).
 pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite fields_rename in PH.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ app) as PA;unfold raise in PA;rewrite ArithmeticHereditaryFacts.fact_rename in PA;cbn [map rename_term] in PA;
 rewrite ArithmeticBinaryConstructors.binary_rename in PA.
 pose proof (push 2 B G _ type) as PY;unfold raise in PY;rewrite typing_rename in PY.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact packet].
 unfold raise;cbn [rename_formula].
 match goal with |-derives (?K::?Ctx) _=>
 pose proof (here Ctx K) as V;
 pose proof (matched _ (lifted 2 P) (up 2 z) (up 2 j) (up 2 p) (up 2 w) (up 2 c) (up 2 k) (up 2 D) (up 2 annotation)
 (Var 1) (Var 0) (under _ _ _ PH) V) as actual_pair;
 pose proof (ArithmeticWorkerBodyRankOneOrigin.observed _ (up_parameters 2 (kernel P)) (Succ (up 2 (rank P))) (up 2 (depth P)) (up 2 D)
 (up 2 annotation) (up 2 p) (up 2 k) (up 2 (actual P)) (Var 1) (Var 0) (up 2 F) (up 2 A)
 (under _ _ _ PM) V (under _ _ _ PA) (under _ _ _ PY)) as same end.
 apply and_intro;[eapply left_equality;[eapply and_left;exact same|eapply and_left;exact actual_pair]|
 eapply transitivity;[eapply and_right;exact actual_pair|eapply and_right;exact same]].
Defined.

End ArithmeticWorkerBodySpineObservation.
Print Assumptions ArithmeticWorkerBodySpineObservation.generated.

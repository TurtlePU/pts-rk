(** Recover captured environment operations in a small finite hereditary
    model. Each recovery uses the literal data-based head bound; the current
    worker's entire carrier never becomes the next replay input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroSelection ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosureShiftPrice
 ArithmeticUniformRawReplacement ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticEnvironmentShiftRecovery
 ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupShift ArithmeticEnvironmentLookupShiftSyntax
 ArithmeticEnvironmentShiftPolynomial ArithmeticPolynomialEnvironmentBounds ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticFusedZeroFrameWitnesses
 ArithmeticPolynomialShift ArithmeticPolynomialShiftSyntax ArithmeticPolynomialEnvironmentSyntax ArithmeticPolynomialEnvironmentTotality.
Module ArithmeticFusedClosureShiftModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation D:=ArithmeticFusedClosureShiftPrice.seed.
Local Abbreviation cost:=ArithmeticFusedClosureShiftPrice.cost.
Local Abbreviation query:=ArithmeticHereditaryProgram.query.
Definition models K b X:=And (conditions K)
 (And (ArithmeticHereditaryFacts.model (D b) (syntax_table K) (Succ (syntax_bound K)) X (Succ (D b)))
 (And (Le (cost b) (syntax_bound K)) (Le (cost b) (worker_bound K)))).
Lemma models_ren K b X f:rename_formula f (models K b X)=models (rename_parameters f K) (rename_term f b) (rename_term f X).
Proof. unfold models;cbn [rename_formula];rewrite conditions_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticFusedClosureShiftPrice.seed_ren,ArithmeticFusedClosureShiftPrice.cost_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Local Ltac charge H:=eapply transitive;[|exact H];unfold cost;ArithmeticFusedZeroSelection.pick.
Definition from_room G J K m X (R:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (MX:derives G (ArithmeticHereditaryFacts.model (D (ArithmeticFusedAtomicAppendBudget.budget m))
 (syntax_table K) (Succ (syntax_bound K)) X (Succ (D (ArithmeticFusedAtomicAppendBudget.budget m))))):
 derives G (models K (ArithmeticFusedAtomicAppendBudget.budget m) X).
Proof. apply and_intro;[field R|apply and_intro;[exact MX|apply and_intro]].
 all: (eapply transitive;[|field R];unfold ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick).
Defined.
Section Recover.
Context (G:list formula) (K:parameters) (b X:term) (M:derives G (models K b X)).
Let MK:=and_left _ _ _ M.
Let MX:=and_left _ _ _ (and_right _ _ _ M).
Let CS:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)).
Let CW:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)).
Definition scope n k E (BN:derives G (Le n b)) (BK:derives G (Le k b)) (BE:derives G (Le E b))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped K n k E)):
 derives G (ArithmeticHereditaryFacts.fact X (Succ (D b)) ArithmeticHereditaryProgram.EnvScope [n;k;E]).
Proof.
 eapply (ArithmeticPolynomialEnvironmentScopeRecovery.recover G (syntax_bound K) (syntax_table K)
 (worker_bound K) (worker_table K) (syntax_bound K) (syntax_table K) (D b) X E n k);
 [exact (original_model _ _ MK)|exact (worker_model _ _ MK)|exact (original_model _ _ MK)|exact MX|charge CS|exact SC|].
 eapply transitive;[exact (ArithmeticUniformRawReplacement.environment_bound G b n k E BN BK BE)|].
 unfold D,ArithmeticFusedClosureShiftPrice.seed;ArithmeticFusedZeroSelection.pick.
Defined.
Definition shift E F (BE:derives G (Le E b))
 (SH:derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.EnvShift [E;F])):
 derives G (ArithmeticHereditaryFacts.fact X (Succ (D b)) ArithmeticHereditaryProgram.EnvShift [E;F]).
Proof.
 eapply (ArithmeticEnvironmentShiftRecovery.recover G (syntax_bound K) (syntax_table K) (worker_bound K) (worker_table K)
 (syntax_bound K) (syntax_table K) (D b) X E F);
 [exact (original_model _ _ MK)|exact (worker_model _ _ MK)|exact (original_model _ _ MK)|exact MX|charge CS|exact SH|].
 eapply transitive;[eapply ArithmeticPolynomialEnvironmentBounds.shift_head;[exact BE|exact (ArithmeticEnvironmentShiftPolynomial.bound G
 (syntax_bound K) (worker_bound K) (syntax_table K) (worker_table K) E F (original_model _ _ MK) (worker_model _ _ MK) SH)]|].
 unfold D,ArithmeticFusedClosureShiftPrice.seed;ArithmeticFusedZeroSelection.pick.
Defined.
Definition environment_shift n k E (BN:derives G (Le n b)) (BK:derives G (Le k b)) (BE:derives G (Le E b))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped K n k E)):
 derives G (ArithmeticPolynomialEnvironmentSyntax.certificate (worker_bound K) (worker_table K) n k E).
Proof.
 exact (ArithmeticPolynomialEnvironmentTotality.shift_total G (syntax_bound K) (D b) (syntax_table K)
 (syntax_bound K) (syntax_table K) X (worker_bound K) (worker_table K) n k E
 (original_model G K MK) (original_model G K MK) MX (worker_model G K MK)
 ltac:(charge CS) ltac:(charge CW) (scope n k E BN BK BE SC)).
Defined.
Definition get E i x (BE:derives G (Le E b)) (BI:derives G (Le i b)) (BX:derives G (Le x b))
 (GET:derives G (ArithmeticTypedEnvironmentSyntax.get K E i x)):
 derives G (ArithmeticHereditaryFacts.fact X (Succ (D b)) ArithmeticHereditaryProgram.EnvGet [E;i;x]).
Proof.
 eapply (ArithmeticEnvironmentLookupReconstruction.reconstruct G (worker_bound K) (syntax_table K) (Succ (syntax_bound K))
 (worker_table K) (D b) (syntax_table K) (Succ (syntax_bound K)) X E i x);[exact (worker_model _ _ MK)|exact MX|exact GET|].
 eapply transitive with (t:=query ArithmeticHereditaryProgram.EnvGet [b;b;b]).
 - unfold query,ArithmeticCheckerProgram.invoke;repeat first [exact BE|exact BI|exact BX|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - unfold D,ArithmeticFusedClosureShiftPrice.seed;ArithmeticFusedZeroSelection.pick.
Defined.
Definition lookup_shift E F i x (BE:derives G (Le E b)) (BI:derives G (Le i b)) (BX:derives G (Le x b))
 (SH:derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (GET:derives G (ArithmeticTypedEnvironmentSyntax.get K E i x)):
 derives G (ArithmeticEnvironmentLookupShiftSyntax.certificate (D b) (syntax_table K) (Succ (syntax_bound K))
 (worker_bound K) (worker_table K) F i x).
Proof.
 exact (ArithmeticEnvironmentLookupShift.lookup_transport G (D b) (syntax_table K) (Succ (syntax_bound K)) X
 (worker_bound K) (worker_table K) E F i x MX (worker_model _ _ MK)
 ltac:(charge CW) (shift E F BE SH) (get E i x BE BI BX GET)).
Defined.
Definition value_shift n V (BN:derives G (Le n b)) (BV:derives G (Le V b))
 (SV:derives G (ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) ArithmeticCheckerProgram.Scope [n;V])):
 derives G (ArithmeticPolynomialShiftSyntax.result (syntax_bound K) (syntax_table K) n Zero V).
Proof.
 assert (BD:derives G (Le b (D b))) by (unfold D,ArithmeticFusedClosureShiftPrice.seed;ArithmeticFusedZeroSelection.pick).
 eapply ArithmeticPolynomialShift.construct;[exact (original_model _ _ MK)|exact (original_model _ _ MK)| |apply zero|exact SV].
 eapply (ArithmeticPolynomialEnvironmentBounds.shift_cover G (D b));
 [charge CS|exact (transitive _ _ _ _ BN BD)|exact (transitive _ _ _ _ BV BD)].
Defined.
End Recover.
Definition allocate G J K m A (R:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (next:forall H f,ArithmeticFusedZeroFrameWitnesses.move G H f->forall X,
 derives H (models (rename_parameters f K) (ArithmeticFusedAtomicAppendBudget.budget (rename_term f m)) X)->
 derives H (rename_formula f A)):derives G A.
Proof.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite ArithmeticFusedRankOneReplaySyntax.room_ren in PR.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (D (ArithmeticFusedAtomicAppendBudget.budget m))
 (syntax_table K) (Succ (syntax_bound K)) (Succ (D (ArithmeticFusedAtomicAppendBudget.budget m))))|].
 match goal with |-derives ?H _=>assert (mv:ArithmeticFusedZeroFrameWitnesses.move G H Datatypes.S)
 by (intros B HB;apply under,renaming;exact HB) end.
 eapply (next _ Datatypes.S mv (Var 0));eapply (from_room _ (rename_parameters Datatypes.S J)
 (rename_parameters Datatypes.S K) (shift_term m) (Var 0));[apply under;exact PR|].
 unfold shift_term;rewrite <-(ArithmeticFusedAtomicAppendBudget.budget_ren m Datatypes.S),
 <-(ArithmeticFusedClosureShiftPrice.seed_ren (ArithmeticFusedAtomicAppendBudget.budget m) Datatypes.S).
 eapply and_right;apply here.
Defined.
Definition construct_shift G J K m n k E (R:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (BN:derives G (Le n (ArithmeticFusedAtomicAppendBudget.budget m)))
 (BK:derives G (Le k (ArithmeticFusedAtomicAppendBudget.budget m)))
 (BE:derives G (Le E (ArithmeticFusedAtomicAppendBudget.budget m)))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped K n k E)):
 derives G (ArithmeticPolynomialEnvironmentSyntax.certificate (worker_bound K) (worker_table K) n k E).
Proof.
 eapply (allocate G J K m (ArithmeticPolynomialEnvironmentSyntax.certificate (worker_bound K) (worker_table K) n k E) R).
 intros H f mv X MX;rewrite ArithmeticPolynomialEnvironmentSyntax.certificate_rename.
 pose proof (mv _ BN) as PN;cbn [rename_formula] in PN;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in PN.
 pose proof (mv _ BK) as PK;cbn [rename_formula] in PK;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in PK.
 pose proof (mv _ BE) as PE;cbn [rename_formula] in PE;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in PE.
 pose proof (mv _ SC) as PS;rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename in PS.
 exact (environment_shift H (rename_parameters f K) (ArithmeticFusedAtomicAppendBudget.budget (rename_term f m)) X MX
 (rename_term f n) (rename_term f k) (rename_term f E) PN PK PE PS).
Defined.
End ArithmeticFusedClosureShiftModels.
Print Assumptions ArithmeticFusedClosureShiftModels.scope.
Print Assumptions ArithmeticFusedClosureShiftModels.lookup_shift.
Print Assumptions ArithmeticFusedClosureShiftModels.allocate.
Print Assumptions ArithmeticFusedClosureShiftModels.value_shift.
Print Assumptions ArithmeticFusedClosureShiftModels.construct_shift.

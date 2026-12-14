(** Export actual ReadN into an arbitrary sufficiently large common
    Standard chain. Counts, endpoint scopes and output normality are derived;
    the three temporary standardization tables are constructed internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticNormalCarrier ArithmeticReadbackNormalTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandardModels
 ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax ArithmeticReadbackCostProgram.
Module ArithmeticReadbackCommonChain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition seed B V R T:=ArithmeticReadbackStandardParameters.ReadbackStandardParameters V T R (Succ B) Zero Zero Zero Zero Zero Zero.
Lemma seed_rename B V R T rho : ArithmeticReadbackStandardParameters.rename_parameters rho (seed B V R T)=seed (rename_term rho B) (rename_term rho V) (rename_term rho R) (rename_term rho T).
Proof. reflexivity. Qed.
Definition capacities B V W:=And (ArithmeticStandardChainSyntax.covers W B V (ArithmeticStandardBounds.limit V) (ArithmeticStandardBounds.limit V))
 (And (Le (ArithmeticNormalCarrier.limit V) W) (Le (invoke Scope [V;V]) W)).
Definition limit B V:=ArithmeticStandardChainSyntax.carrier
 (Add (ArithmeticNormalCarrier.limit V) (invoke Scope [V;V])) B V (ArithmeticStandardBounds.limit V) (ArithmeticStandardBounds.limit V).
Lemma capacities_rename B V W rho : rename_formula rho (capacities B V W)=capacities (rename_term rho B) (rename_term rho V) (rename_term rho W).
Proof. unfold capacities;cbn [rename_formula];rewrite ArithmeticStandardChainSyntax.covers_rename,!ArithmeticStandardBounds.limit_rename,ArithmeticNormalCarrier.limit_rename,invoke_rename;reflexivity. Qed.
Definition capacity G B V : derives G (capacities B V (limit B V)).
Proof.
 apply and_intro;[apply ArithmeticStandardChainSyntax.capacity|].
 apply and_intro;eapply transitive;[|apply ArithmeticStandardChainSyntax.extra| |apply ArithmeticStandardChainSyntax.extra];
 [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition counted W S n t c v:=BEx c (ArithmeticStandardProgram.fact (shift_term W) (shift_term S) (shift_term n) (shift_term t) (Var 0) (shift_term v)).
Lemma counted_rename W S n t c v rho : rename_formula rho (counted W S n t c v)=counted (rename_term rho W) (rename_term rho S) (rename_term rho n) (rename_term rho t) (rename_term rho c) (rename_term rho v).
Proof. unfold counted,BEx;cbn [rename_formula];rewrite ArithmeticStandardProgram.fact_rename,!rename_shift;reflexivity. Qed.
Lemma counted_subst W S n t c v rho : subst_formula rho (counted W S n t c v)=counted (subst_term rho W) (subst_term rho S) (subst_term rho n) (subst_term rho t) (subst_term rho c) (subst_term rho v).
Proof. unfold counted,BEx;cbn [subst_formula];rewrite ArithmeticStandardProgram.fact_subst,!lift_shift;reflexivity. Qed.
Definition counted_intro G W S n t c v i (BI:derives G (Le i c))
 (HI:derives G (ArithmeticStandardProgram.fact W S n t i v)) : derives G (counted W S n t c v).
Proof. apply (ex_intro _ _ i);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticStandardProgram.fact_subst,!instantiate_shift_term;cbn [subst_term replace_zero];rewrite ?instantiate_shift_term;apply and_intro;assumption. Defined.
Definition input B V R T n t c v:=And (model B R (Succ B))
 (And (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V))
 (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.ReadN [n;t;c;v])).
Lemma input_rename B V R T n t c v rho : rename_formula rho (input B V R T n t c v)=input (rename_term rho B) (rename_term rho V) (rename_term rho R) (rename_term rho T) (rename_term rho n) (rename_term rho t) (rename_term rho c) (rename_term rho v).
Proof. unfold input;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition after_count G B V R T W U N H S n t c v H0 S0 K i
 (HI:derives G (input B V R T n t c v))
 (HM:derives G (ArithmeticStandardChainSyntax.common W U N H S))
 (HC:derives G (ArithmeticStandardChainSyntax.covers W B V (ArithmeticStandardBounds.limit V) (ArithmeticStandardBounds.limit V)))
 (HP:derives G (ArithmeticReadbackStandardModelSyntax.point (seed B V R T) H0 S0 K))
 (BI:derives G (Le i c))
 (HS:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardBounds.limit V) S0 n t i v)) : derives G (counted W S n t c v).
Proof.
 eapply counted_intro;[exact BI|].
 eapply ArithmeticStandardChainTransport.standard_fact;[|exact HM|exact HC|exact HS].
 apply and_intro;[eapply and_left;exact HI|].
 apply and_intro;[eapply and_left;eapply and_right;exact HI|].
 apply and_intro;[eapply and_left;exact HP|eapply and_left;eapply and_right;exact HP].
Defined.
Definition after_models G B V R T W U N H S n t c v H0 S0 K
 (HI:derives G (input B V R T n t c v))
 (HM:derives G (ArithmeticStandardChainSyntax.common W U N H S))
 (HC:derives G (ArithmeticStandardChainSyntax.covers W B V (ArithmeticStandardBounds.limit V) (ArithmeticStandardBounds.limit V)))
 (HP:derives G (ArithmeticReadbackStandardModels.matrix (seed B V R T) true n t c v H0 S0 K)) : derives G (counted W S n t c v).
Proof.
 pose proof (and_left _ _ _ HP) as MP.
 pose proof (and_right _ _ _ HP) as HR.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite input_rename in PI.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticStandardChainSyntax.common_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite ArithmeticStandardChainSyntax.covers_rename,!ArithmeticStandardBounds.limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S MP) as PP;rewrite ArithmeticReadbackStandardModelSyntax.point_rename,seed_rename in PP.
 unfold ArithmeticReadbackStandardOutput.result in HR.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite counted_rename.
 eapply after_count;[relax PI|relax PM|relax PC|relax PP|eapply and_left;apply here|].
 rewrite <-ArithmeticStandardBounds.limit_rename;eapply and_right;eapply and_right;apply here.
Defined.
Definition standard G B V R T W U N H S n t c v
 (HI:derives G (input B V R T n t c v))
 (HM:derives G (ArithmeticStandardChainSyntax.common W U N H S))
 (HC:derives G (ArithmeticStandardChainSyntax.covers W B V (ArithmeticStandardBounds.limit V) (ArithmeticStandardBounds.limit V))) : derives G (counted W S n t c v).
Proof.
 pose proof (ArithmeticReadbackStandardModels.construct G (seed B V R T) true n t c v
 (and_left _ _ _ (and_right _ _ _ HI)) (and_right _ _ _ (and_right _ _ _ HI))) as HP.
 pose proof (push 3 (ArithmeticReadbackStandardModelSyntax.storage (seed B V R T)) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite input_rename in PI.
 pose proof (push 3 (ArithmeticReadbackStandardModelSyntax.storage (seed B V R T)) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite ArithmeticStandardChainSyntax.common_rename in PM.
 pose proof (push 3 (ArithmeticReadbackStandardModelSyntax.storage (seed B V R T)) G _ HC) as PC;unfold ArithmeticQuantifierBlocks.raise in PC;rewrite ArithmeticStandardChainSyntax.covers_rename,!ArithmeticStandardBounds.limit_rename in PC.
 unfold ArithmeticReadbackStandardModels.package in HP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold ArithmeticQuantifierBlocks.raise;rewrite counted_rename.
 eapply after_models;[relax PI|relax PM|relax PC|].
 rewrite <-seed_rename;apply here.
Defined.
Definition endpoint_scope G B V R T W U N H S n t c v (out:bool)
 (HI:derives G (input B V R T n t c v))
 (HM:derives G (ArithmeticStandardChainSyntax.common W U N H S))
 (HC:derives G (capacities B V W)) : derives G (fact U (Succ W) Scope [n;if out then v else t]).
Proof.
 pose proof (and_left _ _ _ HI) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HI)) as MT.
 pose proof (and_right _ _ _ (and_right _ _ _ HI)) as HR.
 eapply (ArithmeticReadbackScopes.endpoint_scope G ArithmeticReadbackScopeSyntax.NormalRead out V B W R T U n t c v).
 - exact (ArithmeticStandardChainSyntax.cover_a G W B V _ _ (and_left _ _ _ HC)).
 - exact MR.
 - exact (ArithmeticStandardChainSyntax.original G W W W W U N H S HM).
 - exact MT.
 - exact HR.
 - eapply transitive;[|eapply and_right;eapply and_right;exact HC].
   apply pair_monotone;[apply reflexive|].
   apply pair_monotone;[apply reflects;exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v] 0 HR)|].
   apply pair_monotone;[|apply reflexive].
   destruct out;apply reflects;
   [exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v] 3 HR)|
    exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v] 1 HR)].
Defined.
Definition output_normal G B V R T W U N H S n t c v
 (HI:derives G (input B V R T n t c v))
 (HM:derives G (ArithmeticStandardChainSyntax.common W U N H S))
 (HC:derives G (capacities B V W)) : derives G (ArithmeticNormalizedFacts.fact N (Succ W) ArithmeticNormalizedProgram.Normal [n;v]).
Proof.
 eapply (ArithmeticReadbackNormalTransport.readback_normal G true V W B W R U T N n t c v).
 - exact (ArithmeticStandardChainSyntax.cover_a G W B V _ _ (and_left _ _ _ HC)).
 - eapply and_left;eapply and_right;exact HC.
 - eapply and_left;exact HI.
 - exact (ArithmeticStandardChainSyntax.original G W W W W U N H S HM).
 - eapply and_left;eapply and_right;exact HI.
 - exact (ArithmeticStandardChainSyntax.normal G W W W W U N H S HM).
 - eapply and_right;eapply and_right;exact HI.
Defined.
Definition result W R N S n t c v:=And (fact R (Succ W) Scope [n;t])
 (And (fact R (Succ W) Scope [n;v])
 (And (ArithmeticNormalizedFacts.fact N (Succ W) ArithmeticNormalizedProgram.Normal [n;v]) (counted W S n t c v))).
Lemma result_rename W R N S n t c v rho : rename_formula rho (result W R N S n t c v)=result (rename_term rho W) (rename_term rho R) (rename_term rho N) (rename_term rho S) (rename_term rho n) (rename_term rho t) (rename_term rho c) (rename_term rho v).
Proof. unfold result;cbn [rename_formula];rewrite !fact_rename,ArithmeticNormalizedFacts.fact_rename,counted_rename;reflexivity. Qed.
Definition export G B V R T W U N H S n t c v
 (HI:derives G (input B V R T n t c v))
 (HM:derives G (ArithmeticStandardChainSyntax.common W U N H S))
 (HC:derives G (capacities B V W)) : derives G (result W U N S n t c v).
Proof.
 apply and_intro;[exact (endpoint_scope G B V R T W U N H S n t c v false HI HM HC)|].
 apply and_intro;[exact (endpoint_scope G B V R T W U N H S n t c v true HI HM HC)|].
 apply and_intro;[exact (output_normal G B V R T W U N H S n t c v HI HM HC)|].
 exact (standard G B V R T W U N H S n t c v HI HM (and_left _ _ _ HC)).
Defined.
End ArithmeticReadbackCommonChain.
Print Assumptions ArithmeticReadbackCommonChain.export.

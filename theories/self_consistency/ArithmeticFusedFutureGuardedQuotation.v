(** A computed declaration is normal and has a bounded identity readback
    in the already selected low observer.  Only numerical quotation reserves
    and the actual compact environment are required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticRelativeModelCarrier ArithmeticStructuralCallBounds ArithmeticPolynomialWorkerScope
 ArithmeticRawNormalRecovery ArithmeticRawNormalRecoverySyntax ArithmeticFusedDomainQuotation ArithmeticNormalQuotation ArithmeticQuoteOutputSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedZeroSelection
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureComputedEntry ArithmeticFusedEnvironmentWidth ArithmeticTypedModelSyntax.
Module ArithmeticFusedFutureGuardedQuotation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation small:=ArithmeticFusedDomainQuotation.small.
Local Abbreviation cap:=ArithmeticFusedDomainQuotation.capacity.
Local Abbreviation srcb:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation srcr:=ArithmeticTypingOffsetParameters.src_original.
Local Abbreviation srct:=ArithmeticTypingOffsetParameters.src_aux.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation allowance s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition resources N P D:=And (conditions N) (And (valid P)
 (And (Le (ArithmeticPolynomialWorkerScope.capacity D) (srcb P)) (Le (cap D) (srcb P)))).
Lemma resources_ren N P D f:rename_formula f (resources N P D)=
 resources (rename_parameters f N) (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f D).
Proof. unfold resources;cbn [rename_formula];rewrite conditions_rename,ArithmeticTypingOffsetSetup.conditions_rename,
 ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;reflexivity. Qed.
Definition from_model G N P D M n u (r:derives G (resources N P D))
 (mm:derives G (ArithmeticNormalizedFacts.model (small D) (srcr P) (Succ (srcb P)) M (Succ (small D))))
 (bn:derives G (Le n D)) (bu:derives G (Le u D)) (nu:derives G (normal N n u)):
 derives G (ArithmeticQuoteOutputSyntax.certificate true (srcb P) (srct P) n u).
Proof.
 assert (mn:derives G (conditions N)) by (field r).
 assert (mp:derives G (valid P)) by (field r).
 pose proof (ArithmeticTypingOffsetSetup.source_original _ _ mp) as mo.
 eapply ArithmeticNormalQuotation.quote_normal;
 [exact mm|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mp)|field r|].
 eapply (ArithmeticRawNormalRecovery.recover _ true);
 [exact (normal_model _ _ mn)|exact mo|exact mm|apply reflexive|exact nu| |].
 - exact (ArithmeticPolynomialWorkerScope.from_normal _ N D _ _ n u mn mo ltac:(field r) bn bu nu).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact bn|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact bu|apply reflexive].
Defined.
Definition quote_into G N P D n u (r:derives G (resources N P D))
 (bn:derives G (Le n D)) (bu:derives G (Le u D)) (nu:derives G (normal N n u)):
 derives G (ArithmeticQuoteOutputSyntax.certificate true (srcb P) (srct P) n u).
Proof.
 pose proof (renaming _ _ Datatypes.S r) as rr;rewrite resources_ren in rr.
 pose proof (renaming _ _ Datatypes.S bn) as nn.
 pose proof (renaming _ _ Datatypes.S bu) as uu.
 pose proof (renaming _ _ Datatypes.S nu) as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (small D) (srcr P) (Succ (srcb P)) (Succ (small D)))|].
 unfold shift_formula;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 eapply (from_model _ (rename_parameters Datatypes.S N) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
  (shift_term D) (Var 0));
 [apply under;exact rr| |apply under;exact nn|apply under;exact uu|apply under;exact nf].
 unfold shift_term;rewrite <-ArithmeticFusedDomainQuotation.small_rename;eapply and_right;apply here.
Defined.
Definition credit G s x (h:derives G (Le x (price s))):derives G (Le x (srcb (target s))).
Proof.
 eapply transitive;[exact h|].
 change (derives G (Le (price s) (ArithmeticFusedFutureObserverChoice.input_at
  (origin s) (worker s) (width s) (bound s) (price s) (duration s)
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))))).
 unfold ArithmeticFusedFutureObserverChoice.input_at;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition compact_bound G (is_normal:bool) s:
 derives G (Le (if is_normal then normal_bound (K s) else syntax_bound (K s)) (srcb (target s))).
Proof.
 change (derives G (Le (if is_normal then normal_bound (K s) else syntax_bound (K s)) (ArithmeticFusedFutureObserverChoice.input_at
  (origin s) (worker s) (width s) (bound s) (price s) (duration s)
  (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))))).
 unfold ArithmeticFusedFutureObserverChoice.input_at;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticFusedFutureObserverChoice.input;eapply transitive;[|ArithmeticFusedZeroSelection.pick].
 unfold ArithmeticTypedModelSyntax.syntax_limit;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold ArithmeticFusedFutureObserverChoice.hi;destruct is_normal;ArithmeticFusedZeroSelection.pick.
Defined.
Definition ready G s v (h:derives G (start s v))
 (bs:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (allowance s)) (price s)))
 (br:derives G (Le (cap (allowance s)) (price s))):
 derives G (resources (K s) (target s) (allowance s)).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 apply and_intro;[field (and_left _ _ _ rr)|apply and_intro;[|apply and_intro;apply credit;assumption]].
 field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h)))).
Defined.
Definition computed G s v t A u V (h:derives G (start s v))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V)):
 derives G (normal (K s) (depth v) u).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 eapply ArithmeticHereditaryNormal.replace_normal;
 [field (and_left _ _ _ rr)|field (and_left _ _ _ (and_right _ _ _ out))|exact en].
Defined.
Definition low_normal G s v t A u V (h:derives G (start s v))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V)):
 derives G (fact (srct (target s)) (Succ (srcb (target s)))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [depth v;u]).
Proof.
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 assert (mk:derives G (conditions (K s))) by (field (and_left _ _ _ rr)).
 assert (mp:derives G (valid (target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [exact (compact_bound _ true s)|exact (compact_bound _ false s)|exact (original_model _ _ mk)|
 exact (ArithmeticTypingOffsetSetup.source_original _ _ mp)|exact (normal_model _ _ mk)|
 exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mp)|exact (computed _ _ _ _ _ _ _ h en out)].
Defined.
Definition quote G s v t A u V (h:derives G (start s v))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V))
 (bs:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (allowance s)) (price s)))
 (br:derives G (Le (cap (allowance s)) (price s))) (bu:derives G (Le u (allowance s))):
 derives G (ArithmeticQuoteOutputSyntax.certificate true (srcb (target s)) (srct (target s)) (depth v) u).
Proof.
 eapply quote_into;[exact (ready _ _ _ h bs br)| |exact bu|exact (computed _ _ _ _ _ _ _ h en out)].
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
  (bound s) (arity v) (domain v) (depth v) (env v))) by (field h).
 eapply transitive;[field rr|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End ArithmeticFusedFutureGuardedQuotation.
Print Assumptions ArithmeticFusedFutureGuardedQuotation.quote_into.
Print Assumptions ArithmeticFusedFutureGuardedQuotation.low_normal.
Print Assumptions ArithmeticFusedFutureGuardedQuotation.quote.

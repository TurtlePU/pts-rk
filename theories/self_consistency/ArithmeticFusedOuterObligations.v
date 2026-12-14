(** Assemble the original three structural rows in the weighted induction.
    The application callback uses the same configured physical box and
    strictly earlier table as the two proved binder rows. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticHereditaryNormalSetup ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticNormalizedProgram
 ArithmeticClauseFormula ArithmeticRelativeHornCases ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure
 ArithmeticTypingRowDescent ArithmeticFusedStagedSource ArithmeticFusedIndexedMemoryDispatch ArithmeticFusedIndexedMemoryFamily
 ArithmeticFusedMemorySource ArithmeticFusedSourceRange ArithmeticFusedOuterBinderBranches
 ArithmeticFusedOuterBinderSource ArithmeticFusedFutureBinderFamily ArithmeticFusedFutureFamilySetup
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFrameEntries ArithmeticFusedFramedFunding
 ArithmeticFusedOuterGrade ArithmeticFusedCapturedNumerics ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterObligations.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation R := ArithmeticFusedIndexedMemoryFamily.rows.
Local Abbreviation schema := ArithmeticFusedIndexedMemoryFamily.schema.
Local Abbreviation origin := ArithmeticFusedFutureFrameEntries.origin.
Local Abbreviation pool := ArithmeticTypingRowDescent.pool_limit.
Local Abbreviation carrier := ArithmeticTypingRowDescent.carrier.
Local Abbreviation family := ArithmeticFusedFutureFamilyInstance.family.
Local Abbreviation configured := ArithmeticFusedFutureFamilySetup.configured.
Local Abbreviation seed := ArithmeticFusedFramedFunding.seed.
Local Abbreviation retained := ArithmeticFusedMemorySource.Retained.
Local Abbreviation logical O s k n w e Z g := (ArithmeticFusedOuterBinderSource.logical O s
 (ArithmeticFusedFutureBinderFamily.source_parameters k n e Zero Zero) w Z g).
Definition application G O s k n w cash Z M := forall j T L x e g,
 let K := origin s in let P := logical O s k n w e Z g in
 configured G s k n w cash Z -> derives G (Le (normal_bound O) (ArithmeticFusedCapturedNumerics.carrier s)) ->
 derives G (R false (family s k n w cash Z) (retained (seed s) O) M cash j) ->
 derives G (ArithmeticTypingRowDescent.state K j T L) -> derives G (Le T (pool K)) -> derives G (Le L (pool K)) ->
 derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) cash) ->
 derives G (Le (Add g (Succ j)) (carrier K)) -> derives G (ArithmeticTypedFamilyClosure.actual schema P x) ->
 ArithmeticRelativeHornCases.branch ArithmeticNormalizedProgram.typing_application G
 (normal_bound K) (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x
 (inst x (ArithmeticTypedFamilyInvariant.property schema P)).
Definition assemble G O s k n w cash Z M (cfg:configured G s k n w cash Z)
 (bo:derives G (Le (normal_bound O) (ArithmeticFusedCapturedNumerics.carrier s)))
 (app:forall J f, ArithmeticFusedZeroFrameWitnesses.move G J f ->
 application J (rename_parameters f O) (ArithmeticFusedFutureFrameEntries.move_setup f s)
 (rename_term f k) (rename_term f n) (rename_term f w) (rename_term f cash) (rename_term f Z) (rename_term f M)):
 ArithmeticFusedIndexedMemoryDispatch.critical G (family s k n w cash Z) (retained (seed s) O) M cash.
Proof.
 intros J f mv j T L x e g ready height ih bt bl st fit literal space dep actual.
 pose (s1:=ArithmeticFusedFutureFrameEntries.move_setup f s).
 pose (O1:=rename_parameters f O).
 pose proof (ArithmeticFusedFutureFamilySetup.transport G J f s k n w cash Z mv cfg) as cfg1.
 pose proof (mv _ bo) as bo1;cbn [rename_formula] in bo1;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in bo1.
 rewrite ArithmeticFusedFutureFamilyInstance.family_ren in *.
 change (ArithmeticFusedStagedSource.move ArithmeticFusedIndexedMemoryFamily.observation (rename_term f)
  (retained (seed s) O)) with (retained (rename_term f (seed s)) O1) in *.
 rewrite ArithmeticFusedOuterGrade.seed_ren in *.
 change (derives J (ArithmeticTypedFamilyClosure.actual schema
   (logical O1 s1 (rename_term f k) (rename_term f n) (rename_term f w) e (rename_term f Z) g) x)) in actual.
 split;[exact (ArithmeticFusedOuterBinderBranches.product J O1 s1 _ _ _ _ _ _ j T L x e g cfg1 bo1 ih st bt bl space dep actual)|].
 split;[exact (ArithmeticFusedOuterBinderBranches.lambda J O1 s1 _ _ _ _ _ _ j T L x e g cfg1 bo1 ih st bt bl space dep actual)|].
 split;[exact (app J f mv j T L x e g cfg1 bo1 ih st bt bl space dep actual)|exact tt].
Defined.
End ArithmeticFusedOuterObligations.
Print Assumptions ArithmeticFusedOuterObligations.assemble.

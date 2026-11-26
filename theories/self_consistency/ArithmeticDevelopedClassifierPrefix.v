(** Read a counted Standard prefix followed by the physical greedy history in a fresh full checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedModelSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSourceSubstitutionDestination ArithmeticGreedyBoundedEndpoint
 ArithmeticProjectedRawInput ArithmeticNeutralTraceReadback ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticTermTowerBounds
 ArithmeticConstructedStandardReadbackSyntax ArithmeticFusedZeroSelection ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypedSourceApplicationReadback ArithmeticGuardedHeadStorePath ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct
 ArithmeticFusedHigherCalleeRead ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticReadbackWitness ArithmeticCapturedLowerEntry ArithmeticTypedSourceProductTyping ArithmeticBetaProductTyping
 ArithmeticNeutralClassifierReadback ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticSubstitutionCrossModel ArithmeticArgumentPruning
 ArithmeticCommonStandardChain ArithmeticStandardChainTransport ArithmeticStandardChainSyntax ArithmeticStandardProgram
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions ArithmeticModelCarrier ArithmeticSeededGreedyReadback ArithmeticNormalHistorySyntax.
Module ArithmeticDevelopedClassifierPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation budget:=ArithmeticNeutralTraceReadback.budget.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound. Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation pi:=(binary TPi).
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Ltac lift m a law:=let h:=fresh in pose proof (m _ a) as h;rewrite law in h;exact h.
Definition finish G n t z Z:=forall J f Y d,mv G J f->derives J(conditions Y)->
 derives J(read Y (rn f n)(rn f t)d(rn f z))->derives J(rename_formula f Z).
Definition unpack G B n t z Z (pkg:derives G(ArithmeticConstructedStandardReadbackSyntax.package B n t z))(go:finish G n t z Z):derives G Z.
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (Add(sx B)(nx B)));intros J f R N T A m _ _ _ _ models.
 pose (Y:=ArithmeticTypedModelSyntax.instance (rn f(Add(sx B)(nx B)))R N T A).
 pose proof (m _ pkg) as transferred;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename in transferred.
 change (derives J (ArithmeticConstructedStandardReadbackSyntax.package (rn f B)(rn f n)(rn f t)(rn f z))) in transferred.
 assert (cs:derives J (Le(sx(rn f B))(syntax_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];pose proof (m _ (ArithmeticAdditionCancellation.extend_right G (sx B)(nx B))) as p;cbn [rename_formula] in p;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in p;exact p. }
 assert (cn:derives J (Le(nx(rn f B))(normal_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];pose proof (m _ (ArithmeticDigitBounds.extend_left G (sx B)(nx B))) as p;cbn [rename_formula] in p;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in p;exact p. }
 pose (chosen:=ArithmeticSourceSubstitutionDestination.transfer _ _ _ _ _ _ models cs cn transferred).
 eapply ex_elim;[exact chosen|]. match goal with |-derives (?F::?D) _=>pose (m1:=ArithmeticSourceModelWitnesses.under_binder J F);pose proof (and_right _ _ _ (here D F)) as r0;pose (K:=F::D) end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change (derives K (read (rename_parameters S Y)(rn S(rn f n))(rn S(rn f t))(Var 0)(rn S(rn f z)))) in r0;rewrite !rename_term_comp in r0.
 exact (go _ _ (rename_parameters S Y)(Var 0)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1)ltac:(lift m1 models conditions_rename)r0).
Qed.
Definition observers (E R N H T:term) (i:nat):=match i with 0|1|2|3=>E|4=>R|5=>N|6=>H|_=>T end.
Definition seed G W R A B C D U F H T n t j y Z
 (mr:derives G(model W R(Succ W)))(scope:derives G(fact R(Succ W) Scope [n;t]))
 (models:derives G(ArithmeticStandardChainSyntax.chain A B C D U F H T))(path:derives G(ArithmeticStandardProgram.fact D T n t j y))
 (go:forall J f h,mv G J f->derives J(ArithmeticSeededGreedyReadback.start h (rn f n)(rn f t)(rn f j)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(E:=ArithmeticStandardChainSyntax.carrier W A B C D).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 4 _);[|exact(ArithmeticCommonStandardChain.construct G E)].
 match goal with |-derives (?X::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G (ArithmeticFiniteSetActions.capacity(Succ E)) X);pose(cm:=here K X) end.
 pose(f:=fun i=>4+i).
 pose proof(m _ models) as ms;rewrite ArithmeticStandardChainSyntax.chain_rename in ms.
 pose proof(m _ path) as tr;rewrite ArithmeticStandardProgram.fact_rename in tr.
 pose proof(m _ mr) as mr1;rewrite model_rename in mr1.
 pose proof(m _ scope) as sc1;rewrite fact_rename in sc1.
 eapply(go _ f (observers (rn f E)(Var 3)(Var 2)(Var 1)(Var 0))m);apply and_intro;[exact cm|apply and_intro].
 - eapply ArithmeticModelCarrier.original_fact;[exact(m _ (ArithmeticStandardChainSyntax.extra G W A B C D))|exact mr1|eapply ArithmeticStandardChainSyntax.original;exact cm|exact sc1].
 - eapply ArithmeticStandardChainTransport.standard_fact;[exact ms|exact cm|exact(m _ (ArithmeticStandardChainSyntax.capacity G W A B C D))|exact tr].
Qed.
Definition through G Q q n t j y z r L A B C D U F H T Z
 (mq:derives G(conditions Q))(mp:derives G(fr q))(nz:derives G(nf Q n z))(scoped:sc G n t)
 (models:derives G(ArithmeticStandardChainSyntax.chain A B C D U F H T))(path:derives G(ArithmeticStandardProgram.fact D T n t j y))
 (walk:derives G(ArithmeticNormalHistorySyntax.history (q 0)(q 5)n y z r L))(go:finish G n t z Z):derives G Z.
Proof.
 destruct scoped as [W [R [mr sr]]];eapply(seed G W R A B C D U F H T n t j y Z mr sr models path).
 intros J f h m started;pose proof(m _ mq) as mm;rewrite conditions_rename in mm.
 pose(q1:=ArithmeticParallelPassObservation.ren f q);pose(Q1:=rename_parameters f Q).
 pose(pkg:=ArithmeticSeededGreedyReadback.from_trace J q1 h (syntax_bound Q1)(syntax_table Q1)(normal_bound Q1)(normal_table Q1)
 (rn f n)(rn f t)(rn f j)(rn f y)(rn f z)(rn f r)(rn f L)(rn f j)(reflexive J _)
 ltac:(lift m mp ArithmeticParallelPassObservation.frame_rename) started (original_model _ _ mm)(normal_model _ _ mm)
 ltac:(lift m walk ArithmeticNormalHistorySyntax.history_rename) ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)).
 eapply(unpack J _ _ _ _ _ pkg);intros K g Y d more my rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go K (fun i=>g(f i))Y d (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)my rd).
Qed.
End ArithmeticDevelopedClassifierPrefix.
Print Assumptions ArithmeticDevelopedClassifierPrefix.through.

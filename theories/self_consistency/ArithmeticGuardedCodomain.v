(** A neutral source application needs only the sorted codomain after
    substitution. Its formation suffices even when the codomain is empty. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticGuardedArgumentWorker ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedSubstitutionSort ArithmeticGuardedArgumentCarriers
 ArithmeticSourceBinderOffsets ArithmeticTypedSingleModelLimits ArithmeticSingleModelSelection ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelContractum ArithmeticParallelNormalEndpoint ArithmeticWorkerBodyZeroOutputs ArithmeticFusedWorkerStep ArithmeticFusedRankOneBeta
 ArithmeticOuterCodomainVariable ArithmeticSelectedCodomainLeaves ArithmeticFactTransport.
Module ArithmeticGuardedCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation tn:=ArithmeticGuardedArgumentWorker.result.
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation data N d n t U:=(ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N) d n t U).
Local Abbreviation done:=ArithmeticFusedWorkerStep.completed.
Local Abbreviation out:=ArithmeticFusedRankOneBeta.output.
Local Abbreviation fund:=ArithmeticGuardedArgumentSelection.funded.
Local Abbreviation sz:=ArithmeticGuardedArgumentSelection.size.
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition input P n D A U a av C c:=And (arg P n D U A a av)(And (Imp (lam U)(Le av Zero))(tn P (Succ n)(xt D A) C (srt c))).
Lemma input_ren P n D A U a av C c f:rename_formula f (input P n D A U a av C c)=input (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f U)(rn f a)(rn f av)(rn f C)(rn f c).
Proof. unfold input;cbn [rename_formula rename_term];rewrite ArithmeticSourceBinderOffsets.input_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticGuardedArgumentWorker.result_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition replay G N q d n D A C U c K r z b (M:derives G (conditions N))(Q:derives G (frm q))(D0:derives G (data N d n C U))
 (W:derives G (done N b Zero n D A C (srt c) U))(Z:derives G (next q n C U K r z)):derives G (sorted N n D z c).
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact Z|];intros J f y m H.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose proof (m _ D0) as dd;rewrite ArithmeticWorkerBodyZeroOutputs.data_rename in dd.
 pose proof (m _ W) as ww;rewrite ArithmeticFusedWorkerStep.completed_rename,ArithmeticArgumentPruning.unary_rename in ww.
 pose proof (ArithmeticGuardedArgumentWorker.original _ _ _ _ _ _ _ _ _ mm (and_left _ _ _ qq) dd ltac:(get H)) as sub.
 pose proof (ArithmeticGuardedArgumentWorker.observe _ _ _ _ _ _ _ _ _ _ _ sub (ArithmeticGuardedSubstitutionSort.determines _ _ _ _ _ mm) ww) as result.
 pose proof (symmetry _ _ _ (ArithmeticParallelNormalEndpoint.from_normal _ _ _ _ _ _ _ mm qq (and_right _ _ _ result) ltac:(get H))) as eqz.
 rewrite ArithmeticOuterCodomainVariable.sorted_ren;apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ result)| |exact (and_right _ _ _ result)];fields.
Qed.
Theorem at_destination G P N q n D A U a av C c K r z
 (M:derives G (conditions P))(N0:derives G (conditions N))(Q:derives G (frm q))(F:derives G (fund N (sz P n D A C C U c)))
 (I:derives G (input P n D A U a av C c))(Z:derives G (next q n C U K r z)):derives G (sorted N n D z c).
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P);[exact M|];intros J f R V IR IV IT IU IA s m mh.
 pose proof (m _ F) as ff;rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticGuardedArgumentSelection.size_ren in ff.
 pose proof (m _ I) as ii;rewrite input_ren in ii.
 pose proof (m _ Z) as zz;rewrite ArithmeticTypedSourceParallelContractum.next_rename in zz.
 pose proof (m _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose proof (m _ N0) as nn;rewrite conditions_rename in nn.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 pose proof (ArithmeticGuardedArgumentSelection.spend J (ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) R V IR IV IT IU IA s)
 (rename_parameters f N)(rn f n)(rn f D)(rn f A)(rn f C)(rn f C)(rn f U)(rn f c) ltac:(rewrite ArithmeticGuardedArgumentSelection.independent;exact ff)) as paid.
 pose proof (and_left _ _ _ ii) as ai;pose proof (and_left _ _ _ ai) as tu;pose proof (and_left _ _ _ (and_right _ _ _ ai)) as ta.
 pose proof (and_right _ _ _ (and_right _ _ _ ii)) as tc.
 rewrite ArithmeticOuterCodomainVariable.sorted_ren.
 eapply replay;[exact nn|exact qq| | |exact zz].
 - eapply ArithmeticGuardedArgumentCarriers.data_from_source;[exact mm|exact nn|get paid|get paid|get paid|exact (and_right _ _ _ tc)|exact (and_right _ _ _ tu)].
 - eapply ArithmeticGuardedArgumentWorker.run;[exact mh|exact nn|get paid|exact (and_left _ _ _ ta)|exact (and_right _ _ _ ta)|exact (and_left _ _ _ tu)|exact (and_right _ _ _ tu)|get ai|near ii|exact (and_left _ _ _ tc)|exact (and_right _ _ _ tc)].
Qed.
End ArithmeticGuardedCodomain.
Print Assumptions ArithmeticGuardedCodomain.at_destination.

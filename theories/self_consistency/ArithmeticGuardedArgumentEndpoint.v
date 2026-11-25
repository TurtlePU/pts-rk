(** The subject and classifier of a guarded substitution follow the two
    actual source histories. Normality of either terminal digit is derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport
 ArithmeticGuardedArgumentWorker ArithmeticFusedWorkerStep ArithmeticParallelNormalEndpoint ArithmeticSourceTypedEndpoint ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticWorkerBodyZeroOutputs
 ArithmeticFusedRankOneBeta ArithmeticTypedSingleSetup ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticGuardedSubstitutionSort ArithmeticGuardedArgumentCarriers ArithmeticTypedLiftSetup ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram.
Module ArithmeticGuardedArgumentEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation val:=ArithmeticTypedSourceParallelContractum.next_value.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation data N d n t U:=(ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N) d n t U).
Local Abbreviation done:=ArithmeticFusedWorkerStep.completed.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation source:=ArithmeticTypedSingleSetup.source.
Local Abbreviation young:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation target:=ArithmeticTypedSingleSetup.target.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation room:=ArithmeticFusedRankOneBeta.room.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in get u].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition paid N q d n D A t C U c b1 b2:=And (conditions N)(And (frm q)
 (And (data N d n t U)(And (data N d n C U)
 (And (done N b1 Zero n D A t C U)(done N b2 Zero n D A C (srt c) U))))).
Lemma paid_ren N q d n D A t C U c b1 b2 f:rename_formula f (paid N q d n D A t C U c b1 b2)=
 paid (rename_parameters f N)(ren f q)(rn f d)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f U)(rn f c)(rn f b1)(rn f b2).
Proof. unfold paid;cbn [rename_formula];rewrite conditions_rename,ArithmeticParallelPassObservation.frame_rename,!ArithmeticWorkerBodyZeroOutputs.data_rename,
 !ArithmeticFusedWorkerStep.completed_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition at_rows G N q d n D A t C U c b1 b2 L K r u z y Y (H:derives G (paid N q d n D A t C U c b1 b2))
 (T:derives G (val q n t U L r u y))(B:derives G (val q n C U K r z Y)):derives G (goal N n D u z c).
Proof.
 assert (M:derives G (conditions N)) by (get H).
 assert (P:derives G (frm q)) by (get H).
 pose proof (and_left _ _ _ P) as raw.
 pose proof (ArithmeticGuardedArgumentWorker.original G N (q 2)(q 1) d n U t y M raw ltac:(get H) ltac:(get T)) as sel.
 pose proof (ArithmeticGuardedArgumentWorker.original G N (q 2)(q 1) d n U C Y M raw ltac:(get H) ltac:(get B)) as cls.
 pose proof (ArithmeticGuardedArgumentWorker.observe G N b1 n D A t C U y Y sel cls ltac:(get H)) as a.
 pose proof (ArithmeticGuardedArgumentWorker.observe G N b2 n D A C (srt c) U Y (srt c) cls (ArithmeticGuardedSubstitutionSort.determines _ _ _ _ _ M) ltac:(get H)) as b.
 pose proof (symmetry _ _ _ (ArithmeticParallelNormalEndpoint.from_normal G N q n y u r M P (and_right _ _ _ a) ltac:(get T))) as x.
 pose proof (symmetry _ _ _ (ArithmeticParallelNormalEndpoint.from_normal G N q n Y z r M P (and_right _ _ _ b) ltac:(get B))) as k.
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ a)| |exact (and_right _ _ _ a)| |exact (and_left _ _ _ b)| |exact (and_right _ _ _ b)];eqs.
Qed.
Definition open_next G q n t U L r u X (T:derives G (next q n t U L r u))
 (use:forall J f y,ext G J f->derives J (val (ren f q)(rn f n)(rn f t)(rn f U)(rn f L)(rn f r)(rn f u)y)->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact T|];apply (use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Qed.
Theorem endpoint G N q d n D A t C U c b1 b2 L K r u z (H:derives G (paid N q d n D A t C U c b1 b2))
 (T:derives G (next q n t U L r u))(B:derives G (next q n C U K r z)):derives G (goal N n D u z c).
Proof.
 eapply open_next;[exact T|];intros J f x mv tx.
 pose proof (mv _ B) as bs;rewrite ArithmeticTypedSourceParallelContractum.next_rename in bs.
 pose proof (mv _ H) as hs;rewrite paid_ren in hs;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 eapply open_next;[exact bs|];intros I g y m cy.
 pose proof (m _ hs) as hd;rewrite paid_ren in hd;pose proof (m _ tx) as td;rewrite ArithmeticTypedSourceParallelContractum.next_value_rename in td.
 rewrite ArithmeticSourceTypedEndpoint.typed_ren;eapply at_rows;[exact hd|exact td|exact cy].
Qed.
Local Abbreviation tn:=ArithmeticGuardedArgumentWorker.result.
Definition input P n D A U a av t C c:=And (tn P n D A (srt a))(And (tn P n D U A)
 (And (ArithmeticCheckerFacts.fact (syntax_table P)(Succ(syntax_bound P)) ArithmeticCheckerProgram.Natural [a;av])
 (And (Imp (lam U)(Le av Zero))(And (tn P (Succ n)(xt D A) t C)(tn P (Succ n)(xt D A) C (srt c)))))).
Lemma input_ren P n D A U a av t C c f:rename_formula f (input P n D A U a av t C c)=input (rename_parameters f P)
 (rn f n)(rn f D)(rn f A)(rn f U)(rn f a)(rn f av)(rn f t)(rn f C)(rn f c).
Proof. unfold input;cbn [rename_formula rename_term];rewrite !ArithmeticGuardedArgumentWorker.result_ren,ArithmeticCheckerFacts.fact_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac near H:=first [get H|let z:=constr:(and_left _ _ _ H) in get z|let z:=constr:(and_right _ _ _ H) in near z].
Definition workers G H N n D A U a av t C c
 (HS:derives G (ArithmeticTypedSingleSetup.conditions H))(MN:derives G (conditions N))
 (R:derives G (ArithmeticGuardedArgumentCarriers.reserve H N n D A t C U c))(I:derives G (input (source H) n D A U a av t C c)):
 derives G (And (data N (normal_bound (source H)) n t U)(And (data N (normal_bound (source H)) n C U)
 (And (done N (ArithmeticFusedRankOneBeta.output n t C U) Zero n D A t C U)
 (done N (ArithmeticFusedRankOneBeta.output n C (srt c) U) Zero n D A C (srt c) U)))).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ HS)) as mp.
 apply and_intro;[|apply and_intro;[|apply and_intro]].
 - eapply (ArithmeticGuardedArgumentCarriers.data_from_source G (source H) N);[exact mp|exact MN|get R|get R|get R|near I|near I].
 - eapply (ArithmeticGuardedArgumentCarriers.data_from_source G (source H) N);[exact mp|exact MN|get R|get R|get R|near I|near I].
 - eapply (ArithmeticGuardedArgumentWorker.run G H N n D A U a av t C);[exact HS|exact MN|get R|..];near I.
 - eapply (ArithmeticGuardedArgumentWorker.run G H N n D A U a av C (srt c));[exact HS|exact MN|get R|..];near I.
Qed.
Theorem run G H N q n D A U a av t C c L K r u z
 (HS:derives G (ArithmeticTypedSingleSetup.conditions H))(MN:derives G (conditions N))(Q:derives G (frm q))
 (R:derives G (ArithmeticGuardedArgumentCarriers.reserve H N n D A t C U c))(I:derives G (input (source H) n D A U a av t C c))
 (T:derives G (next q n t U L r u))(B:derives G (next q n C U K r z)):derives G (goal N n D u z c).
Proof. eapply endpoint;[unfold paid;apply and_intro;[exact MN|apply and_intro;[exact Q|exact (workers _ _ _ _ _ _ _ _ _ _ _ _ HS MN R I)]]|exact T|exact B]. Qed.
End ArithmeticGuardedArgumentEndpoint.
Print Assumptions ArithmeticGuardedArgumentEndpoint.endpoint.
Print Assumptions ArithmeticGuardedArgumentEndpoint.run.

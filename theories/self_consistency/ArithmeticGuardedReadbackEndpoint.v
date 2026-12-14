(** The two real dependent readbacks determine the guarded worker outputs.
    This also applies when both substituted terms contain applications. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSingleSetup ArithmeticFusedRankOneBeta ArithmeticGuardedArgumentWorker
 ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedSubstitutionSort ArithmeticGuardedArgumentCarriers ArithmeticNormalReadIdentity
 ArithmeticNeutralClassifierReadback ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticCapturedLowerEntry
 ArithmeticTypedEnvironmentSyntax ArithmeticSingleModelSelection ArithmeticTypedSingleModelLimits ArithmeticHereditaryNormalSyntax ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedReadbackEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation source:=ArithmeticTypedSingleSetup.source.
Local Abbreviation width:=ArithmeticFusedRankOneBeta.output.
Local Abbreviation input:=ArithmeticGuardedArgumentEndpoint.input.
Local Abbreviation work:=ArithmeticGuardedArgumentEndpoint.workers.
Local Abbreviation reserve:=ArithmeticGuardedArgumentCarriers.reserve.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation size:=ArithmeticGuardedArgumentSelection.size.
Local Abbreviation funded:=ArithmeticGuardedArgumentSelection.funded.
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P) n U t u x h).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let p:=constr:(and_right _ _ _ H) in get p].
Local Ltac near H:=first [get H|let p:=constr:(and_left _ _ _ H) in get p|let p:=constr:(and_right _ _ _ H) in near p].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition at_rows G H N n D A U a av t C c u z x h y j
 (HS:derives G (ArithmeticTypedSingleSetup.conditions H))(MN:derives G (conditions N))(PN:derives G (inc (source H) N))
 (R:derives G (reserve H N n D A t C U c))(I:derives G (input (source H) n D A U a av t C c))
 (T:derives G (rhs (source H) n U t u x h))(B:derives G (rhs (source H) n U C z y j)):derives G (goal N n D u z c).
Proof.
 pose proof (work G H N n D A U a av t C c HS MN R I) as rows.
 pose proof (and_left _ _ _ (and_left _ _ _ PN)) as raw.
 pose proof (ArithmeticGuardedArgumentWorker.original G N (syntax_bound(source H))(syntax_table(source H)) (normal_bound(source H)) n U t x MN raw ltac:(get rows) ltac:(get T)) as sel.
 pose proof (ArithmeticGuardedArgumentWorker.original G N (syntax_bound(source H))(syntax_table(source H)) (normal_bound(source H)) n U C y MN raw ltac:(get rows) ltac:(get B)) as cls.
 pose proof (ArithmeticGuardedArgumentWorker.observe G N (width n t C U) n D A t C U x y sel cls ltac:(get rows)) as rb.
 pose proof (ArithmeticGuardedArgumentWorker.observe G N (width n C (srt c) U) n D A C (srt c) U y (srt c) cls (ArithmeticGuardedSubstitutionSort.determines _ _ _ _ _ MN) ltac:(get rows)) as rc.
 pose proof (ArithmeticNormalReadIdentity.readback_identity G true (normal_bound N)(syntax_table N)(Succ(syntax_bound N))(normal_table N) n x h u (normal_model _ _ MN) (and_right _ _ _ rb)
 (ArithmeticTypedSourceTransfer.auxiliary G (source H) N ArithmeticNormalizedProgram.ReadN [n;x;h;u] PN (and_right _ _ _ T))) as ex.
 pose proof (ArithmeticNormalReadIdentity.readback_identity G true (normal_bound N)(syntax_table N)(Succ(syntax_bound N))(normal_table N) n y j z (normal_model _ _ MN) (and_right _ _ _ rc)
 (ArithmeticTypedSourceTransfer.auxiliary G (source H) N ArithmeticNormalizedProgram.ReadN [n;y;j;z] PN (and_right _ _ _ B))) as ey.
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ rb)| |exact (and_right _ _ _ rb)| |exact (and_left _ _ _ rc)| |exact (and_right _ _ _ rc)];eqs.
Qed.
Definition at_destination G P N n D A U a av t C c u z x h y j
 (M:derives G (conditions P))(MN:derives G (conditions N))(PN:derives G (inc P N))
 (F:derives G (funded N (size P n D A t C U c)))(I:derives G (input P n D A U a av t C c))
 (T:derives G (rhs P n U t u x h))(B:derives G (rhs P n U C z y j)):derives G (goal N n D u z c).
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P);[exact M|];intros J f R V IR IV IT IU IA s mv mh.
 pose proof (mv _ F) as ff;rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticGuardedArgumentSelection.size_ren in ff.
 pose proof (mv _ I) as ii;rewrite ArithmeticGuardedArgumentEndpoint.input_ren in ii.
 pose proof (mv _ T) as tt;rewrite ArithmeticNeutralClassifierReadback.pair_ren in tt.
 pose proof (mv _ B) as bb;rewrite ArithmeticNeutralClassifierReadback.pair_ren in bb.
 pose proof (mv _ PN) as qq;rewrite ArithmeticTypedSourceTransfer.includes_rename in qq.
 pose proof (mv _ MN) as oo;rewrite conditions_rename in oo;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 eapply at_rows;[exact mh|exact oo|exact qq|apply ArithmeticGuardedArgumentSelection.spend;rewrite ArithmeticGuardedArgumentSelection.independent;exact ff|exact ii|exact tt|exact bb].
Qed.
Theorem captured G P N s body x h y j (M:derives G (conditions P))(MN:derives G (conditions N))(PN:derives G (inc P N))
 (Guard:derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda (s 2))(Le (s 8) Zero)))
 (F:derives G (funded N (size P (s 0)(s 1)(s 3) body (s 4)(s 2)(s 9))))
 (R:derives G (ArithmeticCapturedLowerEntry.row P s body x h y j)):derives G (goal N (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply (at_destination G P N (s 0)(s 1)(s 3)(s 2)(s 7)(s 8) body (s 4)(s 9)(s 5)(s 6) x h y j);[exact M|exact MN|exact PN|exact F| |get R|get R].
 unfold input;repeat first [get R|exact Guard|apply and_intro].
Qed.
End ArithmeticGuardedReadbackEndpoint.
Print Assumptions ArithmeticGuardedReadbackEndpoint.captured.

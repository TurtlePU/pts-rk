(** Even an empty residual history agrees with a ranked substitution when
    its actual terminal digit is normal. No positivity premise is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticFusedHigherNormalRaw ArithmeticGuardedRankTwoSweep
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedHigherObserved.
Module ArithmeticFusedHigherCompletedHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work N r n U t v:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ (worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [r;Zero;n;t;U;v]).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation hist:=ArithmeticLambdaWorkerProfile.prefix.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition empty G M Q n x z k (pos:derives G (Eq k Zero))(row:derives G (hist M Q n x z k)):derives G (Eq x z).
Proof.
 eapply ex_elim;[exact row|]. match goal with |-derives (?F::?ctx) _=>pose (r:=and_right _ _ _ (here ctx F)) end.
 eapply ArithmeticNormalHistoryTraversal.finish;[apply under;exact (renaming _ _ S pos)|eapply ArithmeticNormalHistorySyntax.last;exact r|eapply ArithmeticNormalHistorySyntax.initial;exact r].
Defined.
Definition rows N q n U t x z k:=And (conditions N)(And (frm q)(And (nf N n U)(And (nf N (Succ n)t)(And (nf N n z)(And (sub q t U x)(hist (q 0)(q 5)n x z k)))))).
Lemma rows_ren N q n U t x z k f:rename_formula f (rows N q n U t x z k)=rows (rename_parameters f N)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f U)
 (rn f t)(rn f x)(rn f z)(rn f k).
Proof. unfold rows;cbn [rename_formula];rewrite conditions_rename,ArithmeticParallelPassObservation.frame_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticParallelPassViewSyntax.contracted_rename,ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.
Definition zero G N q rank n U t x z k v (r:derives G (rows N q n U t x z k))(end0:derives G (Eq k Zero))(w:derives G (work N rank n U t v)):
 derives G (Eq z v).
Proof.
 pose (e:=empty G (q 0)(q 5)n x z k end0 ltac:(field r));pose (back:=symmetry _ _ _ e).
 eapply transitivity;[exact back|]. apply (ArithmeticFusedHigherNormalRaw.same G N q rank n U t v x).
 unfold ArithmeticFusedHigherNormalRaw.data;apply and_intro;[field r|apply and_intro;[field r|apply and_intro;[field r|apply and_intro;[field r|apply and_intro]]]].
 - eapply ArithmeticFactTransport.transport;[|exact (ltac:(field r):derives G (nf N n z))];repeat first [split|apply eq_reflexivity|exact back|exact tt].
 - apply and_intro;[field r|exact w].
Defined.
Definition any G N q n U t x z k v (r:derives G (rows N q n U t x z k))(w:derives G (work N one n U t v)):derives G (Eq z v).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G k)|eapply zero;[apply under;exact r|apply here|apply under;exact w]|].
 eapply ex_elim;[apply here|]. match goal with |-derives (?F::?K) _=>pose (b:=here K F) end.
 pose proof (renaming _ _ S r) as moved;rewrite rows_ren in moved. pose proof (renaming _ _ S w) as rw;rewrite ArithmeticHereditaryFacts.fact_rename in rw.
 eapply ArithmeticGuardedRankTwoSweep.contractum;[apply under,under;field moved|apply under,under;field moved|apply under,under;field moved|apply under,under;field moved|
 apply under,under;exact rw|exact (and_right _ _ _ b)|apply under,under;field moved|apply under,under;field moved].
Defined.
Definition observed G N q n U t x z k (r:derives G (rows N q n U t x z k)):ArithmeticFusedHigherObserved.observation G N one n U t z.
Proof. intros J f move out work0;pose proof (move _ r) as d;rewrite rows_ren in d;eapply any;[exact d|exact work0]. Defined.
End ArithmeticFusedHigherCompletedHistory.
Print Assumptions ArithmeticFusedHigherCompletedHistory.any.

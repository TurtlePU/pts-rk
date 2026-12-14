(** A funded symbolic-grade worker supplies a ReadN certificate at its own
    result. The input is the ordinary raw substitution selected by the
    source sweep, at any number of remaining rounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceLambda ArithmeticTypedSourceSingletonReadback
 ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceTransfer ArithmeticTypedSourceApplicationReadback
 ArithmeticTypedSourceReadbackBudget ArithmeticTypedSourceReadbackHeight ArithmeticTermTowerBounds ArithmeticHereditaryFacts ArithmeticHereditaryProgram
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTypedSourceParallelContractum ArithmeticGuardedArgumentEndpoint
 ArithmeticNeutralClassifierReadback ArithmeticReadbackWitness ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticFusedOuterRootPriceStart ArithmeticFusedOuterCompareRows ArithmeticQuoteOutputSyntax ArithmeticBinaryConstructors
 ArithmeticFusedZeroFrameWitnesses ArithmeticTypedModelSyntax.
Module ArithmeticFusedSymbolicSweepReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation op:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation work:=ArithmeticTypedSourceSingletonReadback.worker.
Local Abbreviation raw:=ArithmeticTypedSourceSingletonReadback.raw. Local Abbreviation read0:=ArithmeticTypedSourcePackets.read.
Local Abbreviation fits:=ArithmeticTypedSourceLeafPackets.fits. Local Abbreviation heads:=ArithmeticTypedSourceSingletonReadback.heads.
Local Abbreviation covers:=ArithmeticTypedSourceSingletonReadback.covers.
Local Abbreviation zero:=ArithmeticOrderDeductions.zero. Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation receipt P n U t out:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P) n U t out).
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation cert K n t:=(ArithmeticQuoteOutputSyntax.certificate true (normal_bound K) (normal_table K) n t).
Local Abbreviation model:=ArithmeticFusedOuterRootPriceStart.model.
Definition pay G K Q X (mq:derives G (conditions Q))(km:model G X K)
 (cs:derives G (Le (tower 615 X) (syntax_bound Q)))(cn:derives G (Le (tower 615 X)(normal_bound Q))):
 derives G (covers K Q).
Proof.
 destruct km as [s n w i]. eapply and_right;eapply (ArithmeticTypedSourceReadbackBudget.from_bound G K Q Zero Zero (tower 615 X)).
 - exact (ArithmeticTypedSourceTransfer.joint _ _ mq).
 - rewrite <-ArithmeticTypedSourceReadbackHeight.cost_exact;eapply ArithmeticTypedSourceReadbackBudget.bound;first [assumption|apply zero].
 - exact cs. - exact cn.
Defined.
Definition seed K r n I U t out:=And (raw K Scope [Succ n;t])(And (raw K Scope [n;U])
 (And (work K ArithmeticHereditaryProgram.Identity [n;I])(And (work K ArithmeticHereditaryProgram.EnvScope [n;n;I])
 (And (fits (worker_bound K)(heads n I U U))(ArithmeticTypedEnvironmentSyntax.replaced K r n (ext I U) t out))))).
Lemma seed_ren K r n I U t out f:rename_formula f (seed K r n I U t out)=seed (rename_parameters f K)(rn f r)(rn f n)(rn f I)(rn f U)(rn f t)(rn f out).
Proof. unfold seed,raw,work;cbn [rename_formula];rewrite !fact_rename,!ArithmeticHereditaryFacts.fact_rename,ArithmeticTypedSourceLambda.fits_rename,
 ArithmeticTypedSourceSubstituteReadback.heads_rename,ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let s:=constr:(and_right _ _ _ h) in field s].
Definition read G K Q r n I U t out x d c (mk:derives G (conditions K))(mq:derives G (conditions Q))
 (fund:derives G (covers K Q))(sq:derives G (Le (syntax_bound K)(syntax_bound Q)))(s:derives G (seed K r n I U t out))
 (rq:derives G (raw K Substitute [Zero;U;t;x])) (arg:derives G (read0 K n U d U))(body:derives G (read0 K (Succ n)t c t)):
 derives G (receipt Q n U t out).
Proof.
 pose (code:=ArithmeticTypedSourceSingletonReadback.classifier G K Q r n I U t x U d c t out mk fund
 (and_left _ _ _ s) rq (and_left _ _ _ (and_right _ _ _ s)) (and_left _ _ _ (and_right _ _ _ s))
 ltac:(field s) ltac:(field s) ltac:(field s) arg body ltac:(field s)).
 pose (sub:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Substitute [Zero;U;t;x] sq (original_model _ _ mk)(original_model _ _ mq)rq).
 eapply ex_elim;[exact code|];unfold shift_formula;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 pose proof (renaming _ _ S sub) as row;rewrite fact_rename in row.
 eapply ArithmeticNeutralClassifierReadback.close;[apply under;exact row|eapply and_right;apply here].
Defined.
Definition at_next G p K Q r n I U t out L rounds seen X
 (mp:derives G (frame p))(mk:derives G (conditions K))(mq:derives G (conditions Q))(fund:derives G (covers K Q))
 (pk:derives G (Le (p 2)(syntax_bound K)))(kq:derives G (Le (syntax_bound K)(syntax_bound Q)))
 (s:derives G (seed K r n I U t out))(qa:derives G (cert K n U))(qb:derives G (cert K (Succ n) t))
 (chosen:derives G (next p n t U L rounds seen))
 (use:forall J f x,mv G J f->derives J (ArithmeticTypedSourceParallelContractum.next_value (ren f p)(rn f n)(rn f t)(rn f U)(rn f L)(rn f rounds)(rn f seen)x)->
 derives J (receipt (rename_parameters f Q)(rn f n)(rn f U)(rn f t)(rn f out))->derives J (rename_formula f X)):
 derives G X.
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact chosen|];intros J f x m value;eapply (use J f x m value).
 pose proof (m _ s) as se;rewrite seed_ren in se. pose proof (m _ mk) as mk0;rewrite conditions_rename in mk0.
 pose proof (m _ mq) as mq0;rewrite conditions_rename in mq0. pose proof (m _ fund) as fun0;rewrite ArithmeticTypedSourceSingletonReadback.covers_rename in fun0.
 pose proof (m _ mp) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 pose (sub:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Substitute [Zero;rn f U;rn f t;x] (m _ pk) (and_left _ _ _ fr) (original_model _ _ mk0)
 (and_left _ _ _ (and_right _ _ _ value))).
 pose proof (m _ qa) as a;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in a.
 pose proof (m _ qb) as b;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in b.
 eapply (ArithmeticFusedOuterCompareRows.open_quote J (rename_parameters f K)(rn f n)(rn f U));[exact a|];intros V g v d ra.
 pose proof (v _ b) as b0;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in b0;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply (ArithmeticFusedOuterCompareRows.open_quote V (rename_parameters g (rename_parameters f K))(rn g (rn f (Succ n)))(rn g (rn f t)));[exact b0|];intros W h w c rb.
 rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 pose (moves:=fun Y (p:derives J Y)=>w _ (v _ p)).
 pose proof (moves _ se) as se1;rewrite !seed_ren in se1.
 pose proof (moves _ mk0) as mk1;rewrite !conditions_rename in mk1. pose proof (moves _ mq0) as mq1;rewrite !conditions_rename in mq1.
 pose proof (moves _ fun0) as fu1;rewrite !ArithmeticTypedSourceSingletonReadback.covers_rename in fu1.
 pose proof (moves _ sub) as su1;rewrite !fact_rename in su1.
 pose proof (w _ ra) as ra1;rewrite ArithmeticTypedSourcePackets.read_rename in ra1.
 eapply (read W (rename_parameters h (rename_parameters g (rename_parameters f K))) (rename_parameters h (rename_parameters g (rename_parameters f Q))) (rn h (rn g (rn f r))) (rn h (rn g (rn f n))) (rn h (rn g (rn f I))) (rn h (rn g (rn f U))) (rn h (rn g (rn f t))) (rn h (rn g (rn f out))) (rn h (rn g x)) (rn h d) c);[exact mk1|exact mq1|exact fu1|exact (moves _ (m _ kq))|exact se1|exact su1|exact ra1|exact rb].
Defined.
End ArithmeticFusedSymbolicSweepReadback.
Print Assumptions ArithmeticFusedSymbolicSweepReadback.at_next.

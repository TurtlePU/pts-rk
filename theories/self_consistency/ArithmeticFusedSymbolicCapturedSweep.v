(** Compare a source sweep with the ordinary classifier ReadN that is
    actually stored in a captured return. The worker can be at any rank.
    Its acceptance and budget produce the second ordinary readback. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedSourceSingletonReadback ArithmeticQuoteOutputSyntax
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticFusedSymbolicSweepReadback ArithmeticGuardedCapturedAlignment
 ArithmeticCapturedLowerEntry ArithmeticGuardedMixedChain ArithmeticSourceModelWitnesses ArithmeticNeutralClassifierReadback ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedSymbolicCapturedSweep.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation cov:=ArithmeticTypedSourceSingletonReadback.covers.
Local Abbreviation seed:=ArithmeticFusedSymbolicSweepReadback.seed.
Local Abbreviation cert K n x:=(ArithmeticQuoteOutputSyntax.certificate true (normal_bound K)(normal_table K)n x).
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation value:=ArithmeticTypedSourceParallelContractum.next_value.
Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Definition compare G p P K Q rank n I U t out L r observed old x h X
 (mp:derives G (frame p))(mk:derives G (conditions K))(mq:derives G (conditions Q))(incl:derives G (inc P Q))(fund:derives G (cov K Q))
 (pk:derives G (Le (p 2)(syntax_bound K)))(kq:derives G (Le (syntax_bound K)(syntax_bound Q)))
 (accept:derives G (seed K rank n I U t out))(qa:derives G (cert K n U))(qb:derives G (cert K (Succ n)t))
 (sweep:derives G (next p n t U L r observed))(captured:derives G (pair P n U t old x h))
 (use:forall J f y,move G J f->derives J (value (ren f p)(rn f n)(rn f t)(rn f U)(rn f L)(rn f r)(rn f observed)y)->
 derives J (Eq (rn f old)(rn f out))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedSymbolicSweepReadback.at_next;[exact mp|exact mk|exact mq|exact fund|exact pk|exact kq|exact accept|exact qa|exact qb|exact sweep|].
 intros J f raw m picked receipt;apply (use J f raw m picked).
 pose proof (m _ incl) as pq;rewrite ArithmeticTypedSourceTransfer.includes_rename in pq.
 pose proof (m _ captured) as row;rewrite ArithmeticNeutralClassifierReadback.pair_ren in row.
 eapply ArithmeticGuardedCapturedAlignment.exposed;[exact pq|exact row|exact receipt].
Defined.
Section Stored.
Context (G:list formula)(k l i j:term)(edge:ArithmeticGuardedMixedChain.link G k l i j).
Let P:=ArithmeticGuardedMixedChain.target _ _ _ _ _ edge. Let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ edge.
Let original:=ArithmeticGuardedMixedChain.second _ _ _ _ _ edge.
Definition classifier p K Q rank I out L r observed X
 (mp:derives G (frame p))(mk:derives G (conditions K))(mq:derives G (conditions Q))(incl:derives G (inc P Q))(fund:derives G (cov K Q))
 (pk:derives G (Le (p 2)(syntax_bound K)))(kq:derives G (Le (syntax_bound K)(syntax_bound Q)))
 (accept:derives G (seed K rank (s 0) I (s 2)(s 4) out))(qa:derives G (cert K (s 0)(s 2)))(qb:derives G (cert K (Succ(s 0))(s 4)))
 (sweep:derives G (next p (s 0)(s 4)(s 2)L r observed))
 (use:forall J f y,move G J f->derives J (value (ren f p)(rn f (s 0))(rn f (s 4))(rn f (s 2))(rn f L)(rn f r)(rn f observed)y)->
 derives J (Eq (rn f (s 6))(rn f out))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (compare G p P K Q rank (s 0) I (s 2)(s 4) out L r observed (s 6)
 (ArithmeticGuardedMixedChain.raw_type1 _ _ _ _ _ edge)(ArithmeticGuardedMixedChain.type_trace1 _ _ _ _ _ edge) X);
 [exact mp|exact mk|exact mq|exact incl|exact fund|exact pk|exact kq|exact accept|exact qa|exact qb|exact sweep|field original|exact use].
Defined.
End Stored.
End ArithmeticFusedSymbolicCapturedSweep.
Print Assumptions ArithmeticFusedSymbolicCapturedSweep.classifier.

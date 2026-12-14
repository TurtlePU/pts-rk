(** At a retained application whose new operator is marked as a
    lambda, the new redex has its literal application prices. A fresh
    lambda at a formerly rigid head must be the captured operand. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepNormal
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticUniformSweepEffects ArithmeticUniformSweepProvenance
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyActiveLayer
 ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopyOperatorView ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyCanonicalQuery.
Module ArithmeticFusedOccurrenceCopyExposedRedex.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation shape0:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q). Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyOperatorCases.fields.
Definition marked_lambda G p d n t l g(M:derives G(model_at p))(D:derives G(entry p d n t l g(Succ Zero))):derives G(shape0 true t).
Proof.
 eapply or_elim;[exact(classical G(shape0 true t))|apply here|apply false_elim].
 eapply imp_elim;[apply arithmetic,successor_nonzero|eapply ArithmeticUniformSweepNormal.rigid_flag;[apply under;exact M|apply under;exact D|apply here]].
Defined.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in get r].
Theorem at_copy G Q p cb P q s r old d z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p old s d r P)(M:derives G(cm cb))(L:loc G(motive Q)p cb P s r false true z f x j i fl xl cap fg fh xg xh k y l g)
 (S:site G(full(motive Q))p q d(Application old)s(r 9))(V:derives G(call(full(motive Q))p d old s r))
 (typed:derives G(Imp(hit cb k f)(key(motive Q)true p(s 1)(s 3)(s 5)xg j))):
 derives G(read(pars p)(z 1)(z 2)(z 4)(z 7)(z 10)).
Proof.
 pose(op:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G Q p cb P s r old d true z f x j i fl xl cap fg fh xg xh k y l g F M L).
 destruct L as [root kids tree left right on lex0 cp];pose(obs:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose(head:=marked_lambda G(pars p)(z 0)(z 1)(z 2)(z 4)(z 6)ltac:(get obs)(fst kids)).
 pose(parts:=ArithmeticOccurrenceCopyDescent.application G cb k y l f x fl xl j(z 2)(z 3)(z 4)(z 5)(z 10)M cp).
 pose(origin:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ tree).
 pose(ask:=ArithmeticFusedOccurrenceCopyPrices.read_entry G(motive Q)p(Succ(z 1))f x fl xl xg j cap xh ltac:(get obs)(and_left _ _ _ right)(and_left _ _ _ origin)).
 assert(J:derives G(Le j(rank p)))by(eapply left_equality;[apply symmetry;eapply and_left;exact parts|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4 root)]).
 pose(answer:=ArithmeticFusedOccurrenceCopyOperatorCases.at_firing G Q p cb P q s r old d(fields z k y l g f fl cap fg fh true)xg j op S V
 (ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4(and_left _ _ _ right)) J head ask typed).
 assert(carry:derives G(Imp(key(motive Q)true p(Succ(z 1))f fl xg j)(key(motive Q)true p(z 1)(z 2)(z 4)xg j)))by(apply imp_intro,under;exact answer).
 eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.read_lambda;[|exact head].
 eapply(ArithmeticFusedOccurrenceCopyActivePrices.application G(motive Q)p old s r P cb d(z 1)k y l g f x fl xl j(z 2)(z 3)(z 4)(z 5)(z 10)cap xg xh(z 0)(z 7)(z 8));
 [exact F|exact M|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 1 root)|exact on|exact tree|eapply and_left;exact right|exact(snd kids)|exact lex0|exact cp|exact carry].
Qed.
End ArithmeticFusedOccurrenceCopyExposedRedex.
Print Assumptions ArithmeticFusedOccurrenceCopyExposedRedex.at_copy.

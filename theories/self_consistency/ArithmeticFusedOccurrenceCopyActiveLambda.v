(** When an active copy starts and ends at a lambda, the physical
    copy recovers both requested grades from its original body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticSelectedStampProgram ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveSite
 ArithmeticFusedOccurrenceCopyActiveBinder ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyHead.
Module ArithmeticFusedOccurrenceCopyActiveLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation lam:=(binary TLam). Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected. Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Theorem at_rows G Q p cb s r P old d n cut y l g A t C i al bl B u C' i' al' bl' xg j cap bg bh cap' ag' ah' bg' bh' flag0
 (F:frame G p old s d r P)(M:derives G(cm cb))(on:derives G(action(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))cut n y l g Zero))
 (lex:derives G(sel(p 9)(guards p)(Succ n)cut(lam A t)(bind C i al bl)g))
 (cp:derives G(move cb cut y l(lam A t)(bind C i al bl)(lam B u)(bind C' i' al' bl')))
 (body:derives G(entry(pars p)cap(Succ(Succ n))t bl bg bh))(root:derives G(entry(pars p)cap' n(lam B u)(bind C' i' al' bl')C' flag0))
 (ann:derives G(entry(pars p)cap' n B al' ag' ah'))(out:derives G(entry(pars p)cap'(Succ n)u bl' bg' bh'))
 (q:derives G(key(motive Q)true p(Succ n)(lam A t)(bind C i al bl)xg j)):derives G(key(motive Q)true p n(lam B u)(bind C' i' al' bl')xg j).
Proof.
 pose(obs:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose(m:=and_left _ _ _ (and_right _ _ _ obs)).
 pose(earlier:=ArithmeticFusedOccurrenceCopyCanonicalQuery.read_lambda G(ArithmeticFusedOccurrenceCopyShiftQuery.base Q)p(Succ n)(lam A t)(bind C i al bl)xg j q
 (ArithmeticFusedOccurrenceCopyHead.shape_at G true(lam A t)A t(eq_reflexivity _ _))).
 pose(pair:=ArithmeticFusedOccurrenceCopyActivePrices.pair G(pars p)(Succ n)A t C i al bl xg j cap bg bh m earlier body).
 pose(eq:=ArithmeticFusedOccurrenceCopyActiveBinder.prices G p old s r P cb d n cut y l g true A t C i al bl B u C' i' al' bl' cap bg bh cap' bg' bh' F M on body out lex cp).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.write_at;
 [exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4 root)|exact ann|exact out|apply symmetry;eapply transitivity;[eapply and_left;exact pair|eapply and_left;exact eq]|apply symmetry;eapply transitivity;[eapply and_right;exact pair|eapply and_right;exact eq]].
Qed.
End ArithmeticFusedOccurrenceCopyActiveLambda.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveLambda.at_rows.

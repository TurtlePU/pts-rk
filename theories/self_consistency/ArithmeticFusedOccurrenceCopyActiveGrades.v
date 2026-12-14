(** Both component calculations for a retained node use actual child
    rows. Even when that child is the selected variable below several
    binders, the effective operand's rank is furnished by the offset
    construction at this very cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticRankedOffsetSupply ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes
 ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticOffsetShiftProgram ArithmeticRankedRedexProgram
 ArithmeticOccurrenceCopyDescent ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand
 ArithmeticFusedOccurrenceCopyOperandRank ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveGrades.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation table:=ArithmeticFusedOccurrenceCopyOperandRank.table.
Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem child G p v s r P cb d n k y l g t b u a c g0 h0 c' g1 h1
 (F:frame G p v s d r P)(M:derives G(cm cb))(room:derives G(Le n(rank p)))
 (on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (before:derives G(ent(pars p)c(Succ n)t b g0 h0))(after:derives G(ent(pars p)c' n u a g1 h1))
 (chosen:derives G(sel p(Succ n)k t b g))(copy:derives G(moves cb k y l t b u a)):derives G(Eq g0 g1).
Proof.
 eapply (ArithmeticRankedOffsetSupply.observer G P(rank p));intros K f Z mv zmodel.
 set(pf:=ren f p);set(sf:=ren f s);set(rf:=ren f r);set(Pf:=ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
 pose (ff:=ArithmeticUniformSweepBeta.lift G p v s d r P K f mv F);pose (M0:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ ff).
 assert (zm:derives K(model(table pf Pf Z))) by (unfold table,pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact zmodel).
 pose proof (mv _ room) as cap;cbn [rename_formula] in cap;rewrite ArithmeticUniformStampObservers.rank_ren in cap.
 pose proof (mv _ on) as offset;unfold action in offset;cbn [rename_formula rename_term] in offset;rewrite ArithmeticOffsetShiftProgram.fact_rename in offset.
 pose (a0:=ArithmeticFusedOccurrenceCopyOperandRank.at_firing K pf v sf rf Pf (ren f cb)Z (rn f d)(rn f k)(rn f n)(rn f y)(rn f l)(rn f g) ff zm cap offset).
 pose proof (mv _ before) as old;pose proof (mv _ after) as new;unfold ent in old,new;rewrite ArithmeticRankedRedexProgram.fact_rename in old,new;cbn [rename_term] in old.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (mv _ copy) as cc;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cc.
 pose proof (mv _ chosen) as sel0;unfold sel in sel0;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in sel0.
 eapply (ArithmeticFusedSymbolicGuardedCopyGrade.copy K(pars pf)(rn f c)(Succ(rn f n))(rn f t)(rn f b)(rn f g0)(rn f h0)(table pf Pf Z)(rn f d)(rn f n)(rn f y)(rn f l)(rn f g)(rf 8)(pars pf)(rn f c')(rn f n)(rn f u)(rn f a)(rn f g1)(rn f h1)(ren f cb)(rn f k)(guard pf)(pf 9)(limit(pf 1))(pf 6)(Succ(rn f n)));
 [get M0|change (derives K(ArithmeticRankedRedexProgram.fact (pf 4)(rank pf)(rn f c)(Succ(rn f n))(rn f t)(rn f b)(rn f g0)(rn f h0)));unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact old|exact zm|eapply and_right;exact a0|get M0|change (derives K(ArithmeticRankedRedexProgram.fact (pf 4)(rank pf)(rn f c')(rn f n)(rn f u)(rn f a)(rn f g1)(rn f h1)));unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact new|exact mm|exact cc|
 exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M0)))))|get M0|exact sel0].
Qed.
End ArithmeticFusedOccurrenceCopyActiveGrades.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveGrades.child.

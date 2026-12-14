(** Recover the rank of the very replacement used at a copied child.
    An arbitrary number of enclosing binders changes its raw code and
    depth while retaining the operand's original stamp, grade and flag. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankStampShiftSupply ArithmeticRankedOffsetSupply ArithmeticOffsetGradeRecovery ArithmeticOffsetSubstitutionSetup ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepFamily ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand.
Module ArithmeticFusedOccurrenceCopyOperandRank.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation bounds:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation tbl:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation ready:=ArithmeticUniformSweepFamily.ready. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Definition table p P Z:=ArithmeticOffsetGradeRecovery.table(size(rank p)(bounds P))Z(tbl P)(Succ(bounds P)).
Definition scope P n t:=raw(tbl P)(Succ(bounds P))Scope[n;t].
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem at_depth G p P cb Z d n0 x label price h k n y l g
 (F:derives G(ready p P))(B:derives G(model(pars p)))(D:derives G(ent(pars p)d n0 x label price h))
 (U:derives G(raw(src P)(Succ(base P))Scope[n0;x]))(M:derives G(model(table p P Z)))(room:derives G(Le n(rank p)))
 (active:derives G(action(settings 6 p cb(extras P n0 x label price))k n y l g Zero)):
 derives G(And(scope P n y)(ent(table p P Z)d n y l g h)).
Proof.
 pose (N:=and_left _ _ _ active);pose (K:=and_right _ _ _ active);pose (L:=and_left _ _ _ K);pose (V:=and_left _ _ _ (and_right _ _ _ K));pose (off:=and_right _ _ _ (and_right _ _ _ K)).
 assert (limit:derives G(Le k(base P))).
 { eapply transitive;[|eapply and_left;eapply and_right;exact F];eapply transitive;[|exact room];eapply right_equality;[apply symmetry;exact N|apply ArithmeticDigitBounds.extend_left]. }
 pose (both:=ArithmeticRankedOffsetSupply.term G P(rank p)(p 4)(p 3)(Succ(p 1))Z d n0 x label price h Zero k y
 ltac:(get F) B D M limit (zero G n0) U off).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact both]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact both]];
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
Qed.
Theorem at_firing G p v s r P cb Z d k n y l g
 (F:frame G p v s d r P)(M:derives G(model(table p P Z)))(room:derives G(Le n(rank p)))
 (on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero)):
 derives G(And(scope P n y)(ent(table p P Z)d n y l g(r 8))).
Proof.
 pose (W:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F);pose (R:=ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F).
 pose (m:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 eapply at_depth;[exact W|get m|eapply and_left;eapply and_left;exact R| |exact M|exact room|exact on].
 eapply ArithmeticUniformSweepFamily.argument;[exact W|exact m|eapply ArithmeticUniformSweepBetaSource.arg_scope;exact F].
Qed.
End ArithmeticFusedOccurrenceCopyOperandRank.
Print Assumptions ArithmeticFusedOccurrenceCopyOperandRank.at_firing.

(** The active replacement is the actual zero-cutoff shift by the
    current binder count. Its original term, mark and grade remain in
    the copy workspace, including at arbitrary nested binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetShiftProgram
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftTotality ArithmeticOffsetShiftZero ArithmeticOffsetSubstitutionSetup ArithmeticRankedSubstitutionOffset
 ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformSweepFamily ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyActive
 ArithmeticFusedOccurrenceCopyActiveSite ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyOperand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation model:=ArithmeticCheckerFacts.model. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation num:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation ts:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation cap:=ArithmeticOffsetSubstitutionSetup.offset_bound. Local Abbreviation tb:=ArithmeticOffsetSubstitutionSetup.offset_table.
Local Abbreviation cfg:=ArithmeticOffsetSubstitutionSetup.coherence. Local Abbreviation conditions:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation shifted:=ArithmeticOffsetShiftCoherenceSetup.renamed. Local Abbreviation check:=ArithmeticOffsetShiftProgram.fact.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation cb:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation wrk:=ArithmeticUniformSweepBetaSource.worker.
Definition action (e:fs) k n y l g (_:term):=And(Eq n(Add(e 8)k))(And(Eq l(e 10))(And(Eq g(e 11))(check(e 13)(Succ(e 12))Zero k(e 9)y))).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun e d n t l g h=>ltac:(unfold action;repeat first[apply ArithmeticOffsetShiftProgram.fact_bounded|apply bounded_and|apply bounded_eq]))
 (fun e z d n t l g h E=>ltac:(unfold action;repeat rewrite E;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold action;cbn [rename_formula rename_term];rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold action;cbn [subst_formula subst_term];rewrite ArithmeticOffsetShiftProgram.fact_subst;reflexivity)).
Definition extras P n x l g:=fun i=>nth i [n;x;l;g;cap P;tb P] Zero.
Definition origin G P n x (F:derives G(conditions P))(S:derives G(raw(ts P)(Succ(num P))Scope[n;x])):derives G(shifted(cfg P)Zero Zero x x).
Proof.
 pose (coh:=ArithmeticOffsetSubstitutionSetup.coherence_conditions G P F).
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (num P)(ts P)(cap P)(ArithmeticOffsetSubstitutionSetup.offset_syntax P)(tb P) Zero n Zero x
 (ArithmeticOffsetSubstitutionSetup.source_model _ _ F)(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ coh)(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ coh)
 (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ F)(zero _ _)(zero _ _) S)|].
 match goal with |-derives (?A::?K) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G A);pose proof(mv _ coh) as M;rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename in M;
 pose (hit:=and_right _ _ _ (and_right _ _ _ (here K A))) end.
 unfold shift_formula;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_rename.
 eapply ArithmeticFactTransport.transport;[|exact hit];repeat first[split|exact tt|apply eq_reflexivity|
 eapply ArithmeticOffsetShiftZero.zero_identity;[exact M|exact hit]].
Qed.
Theorem next G p box P n0 x label price k n y l g z
 (F:derives G(ArithmeticUniformSweepFamily.ready p P))(sc:derives G(raw(ts P)(Succ(num P))Scope[n0;x]))
 (rawmodel:derives G(model(box 0)(box 1)(Succ(box 0))))(room:derives G(Le(Succ n)(rank p)))
 (O:derives G(action(settings 6 p box(extras P n0 x label price))k n y l g Zero))
 (S:derives G(raw(box 1)(Succ(box 0))Shift[Zero;y;z])):
 derives G(action(settings 6 p box(extras P n0 x label price))(Succ k)(Succ n) z l g Zero).
Proof.
 pose (E:=and_left _ _ _ O);pose (other:=and_right _ _ _ O);pose (L:=and_left _ _ _ other);pose (G0:=and_left _ _ _ (and_right _ _ _ other));pose (offset:=and_right _ _ _ (and_right _ _ _ other)).
 apply and_intro;[eapply transitivity;[apply successor;exact E|apply symmetry;apply arithmetic,addition_successor]|apply and_intro;[exact L|apply and_intro;[exact G0|]]].
 eapply (ArithmeticRankedSubstitutionOffset.step G P(box 0)(box 1)n0 x k y z);[eapply and_left;exact F|exact rawmodel| |exact sc|exact offset|exact S].
 eapply transitive;[|eapply and_left;eapply and_right;exact F];eapply transitive;[|exact room];apply ArithmeticSuccessorDeductions.successor_monotone.
 eapply right_equality;[apply symmetry;exact E|apply ArithmeticDigitBounds.extend_left].
Qed.
Theorem at_firing G Q A p q d v s r P C a h (S:site G(observed A Q)p q d(op v)s(r 9))
 (V:derives G(call(observed A Q)p d v s r))(F:frame G p v s d r P)(cp:derives G(cert(wrk p s r d)C a h)):
 derives G(ArithmeticFusedOccurrenceCopyActive.active Q motive 10(settings 6 p(cb p s r d C)(extras P(s 1)(r 6)(r 7)(s 7)))(s 1)(r 9)a).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyActiveSite.at_firing G Q motive A 6 (extras P(s 1)(r 6)(r 7)(s 7))p q d v s r P C a h);[exact S|exact V|exact F|exact cp|].
 pose (ready:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F).
 apply and_intro;[apply symmetry;apply arithmetic,addition_zero|apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|]]].
 eapply (origin G P(s 1)(r 6));[eapply and_left;exact ready|eapply ArithmeticUniformSweepFamily.argument;[exact ready|exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ F)]].
Qed.
End ArithmeticFusedOccurrenceCopyOperand.
Print Assumptions ArithmeticFusedOccurrenceCopyOperand.next.
Print Assumptions ArithmeticFusedOccurrenceCopyOperand.at_firing.

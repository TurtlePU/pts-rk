(** A selected source variable inherits the whole previous operand
    tree, even below intervening binders. Its offset starts at zero
    inside that operand and agrees with the effective replacement of
    the actual enclosing copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionCarrier ArithmeticUniformSweepFamily ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepProvenance ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedOccurrenceCopyShiftPrices ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftLayer ArithmeticFusedOccurrenceCopyShiftReconstruction.
Module ArithmeticFusedOccurrenceCopyShiftSelected.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyShiftPrices.tables.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation rules:=ArithmeticFusedOccurrenceCopyShiftLayer.routes.
Local Abbreviation S0:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation T0:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation W:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation R:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation O:=ArithmeticOffsetSubstitutionSetup.offset_bound. Local Abbreviation Y:=ArithmeticOffsetSubstitutionSetup.offset_syntax. Local Abbreviation U:=ArithmeticOffsetSubstitutionSetup.offset_table.
Definition fields P amount:=fun j=>nth j[W P;R P;O P;Y P;U P;amount] Zero.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem operand G Q A p v s r P cb d k n y l g D I H
 (F:frame G p v s d r P)(V:derives G(call(observed A Q)p d v s r))
 (on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (target:derives G(ent(pars p)D n y l I H))(pol:rules G Q p(fields P k)):derives G(good Q p n y l).
Proof.
 pose (m:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose (family:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F).
 pose (cond:=and_left _ _ _ family);pose (right:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F))).
 pose(n0:=s 1);pose(x:=r 6);pose(z:=r 7);pose(price:=s 7).
 pose (eqn:=and_left _ _ _ on);pose (label:=and_left _ _ _ (and_right _ _ _ on));pose (off:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ on))).
 assert (old:derives G(good Q p n0 x z)) by (eapply ArithmeticFusedOccurrenceCopyDeep.root;eapply and_left;do 2 eapply and_right;exact V).
 assert (sc:derives G(raw(T0 P)(Succ(S0 P))Scope[n0;x])) by (eapply ArithmeticUniformSweepFamily.argument;[exact family|exact m|eapply ArithmeticUniformSweepBetaSource.arg_scope;exact F]).
 assert (cap:derives G(Le k(S0 P))).
 { eapply transitive;[|eapply and_left;eapply and_right;exact family];eapply transitive;[|exact(ArithmeticRankedCompactRows.field G(pars p)D n y l I H 1 target)];
   eapply right_equality;[apply symmetry;exact eqn|apply ArithmeticDigitBounds.extend_left]. }
 pose (dest:=ArithmeticOffsetSubstitutionCarrier.offset_scope G P n0 Zero k x y cond cap(zero _ _) sc off).
 assert (mm:derives G(tables p(fields P k))).
 { apply and_intro;[get m|apply and_intro;[exact(ArithmeticOffsetSubstitutionSetup.raw_source_model G P cond)|exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions G P cond))]]. }
 eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact label|].
 eapply (ArithmeticFusedOccurrenceCopyShiftReconstruction.run G Q p(fields P k)D n y z I H mm pol).
 - eapply ArithmeticFactTransport.transport;[|exact target];repeat first[split|apply eq_reflexivity|exact label|exact tt].
 - eapply (ArithmeticFusedOccurrenceCopyShiftChildren.insert G Q p(fields P k)n y z n0 x d price(r 8)Zero);[exact right|exact old|exact eqn|apply zero|exact off|].
   eapply ArithmeticFactTransport.transport;[|exact dest];repeat first[split|apply eq_reflexivity|apply symmetry;exact eqn|exact tt].
Qed.
Theorem selected G Q A p v s r P cb d k n y l g t z u a D I H
 (F:frame G p v s d r P)(V:derives G(call(observed A Q)p d v s r))(M:derives G(cm cb))
 (on:derives G(action(settings 6 p cb(extras P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))
 (cp:derives G(moves cb k y l t z u a))(hit:derives G(picked cb k t))(target:derives G(ent(pars p)D n u a I H))
 (pol:rules G Q p(fields P k)):derives G(good Q p n u a).
Proof.
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G cb k y l t z u a M cp hit).
 eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply symmetry;eapply and_left;exact same|apply symmetry;eapply and_right;exact same|].
 eapply (operand G Q A p v s r P cb d k n y l g D I H F V on);[|exact pol].
 eapply ArithmeticFactTransport.transport;[|exact target];repeat first[split|apply eq_reflexivity|get same|exact tt].
Qed.
End ArithmeticFusedOccurrenceCopyShiftSelected.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftSelected.selected.

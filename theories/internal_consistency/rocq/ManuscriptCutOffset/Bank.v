(** The small offset graph and the independent raw receiver used by its two
    substitution squares. All auxiliary widths are fixed by the old syntax. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetScopeOperations
 ArithmeticSubstitutionTransportCarrier ArithmeticInterchangeCarrier ArithmeticRawStaticModels
 ArithmeticRawSubstitutionModelSyntax ArithmeticRawStaticModelSyntax ArithmeticOffsetShiftEnvelopes
 ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation compact_offsets:=ArithmeticRawSubstitutionModelSyntax.offsets.
Local Abbreviation compact_shifts:=ArithmeticRawSubstitutionModelSyntax.shifts.
Local Abbreviation compact_scopes:=ArithmeticRawSubstitutionModelSyntax.scopes.
Local Abbreviation compact_target:=ArithmeticRawSubstitutionModelSyntax.target.
Definition source:=ArithmeticScopeCarrier.scope_limit.
Definition images W:=ArithmeticOffsetShiftEnvelopes.limit(source W).
Definition completion W:=Add(ArithmeticInterchangeCarrier.limit(images W))(ArithmeticOffsetScopeOperations.limit(images W)).
Definition scopes W:=ArithmeticScopeCarrier.scope_limit(compact_target(completion W)).
Definition shifts W:=ArithmeticShiftEnvelopes.limit(scopes W).
Definition receiver W:=ArithmeticSubstitutionTransportCarrier.limit(shifts W).
Definition instance W Q R (v:nat->term):=let C:=completion W in
 ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters
  (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (images W) C (v 1)(v 2)(v 3))
  (source W)(v 0)(compact_offsets C)(v 4)(v 5)(compact_shifts C)(v 6)
  (compact_scopes C)(v 7)(compact_target C)(v 8)(scopes W)(v 9)(shifts W)(v 10)Q R.
Local Abbreviation raw B S:=(model B S(Succ B)).
Local Abbreviation graph B S T:=(ArithmeticOffsetShiftProgram.model B S(Succ B)T(Succ B)).
Lemma funded G W Q R v
 (dst:derives G(raw Q R))(room:derives G(Le(receiver W)Q))
 (s:derives G(raw(source W)(v 0)))(i:derives G(raw(images W)(v 1)))
 (g:derives G(graph(images W)(v 1)(v 2)))(c:derives G(raw(completion W)(v 3)))
 (compact:derives G(ArithmeticRawStaticModelSyntax.point (completion W)(compact_target(completion W))
  (v 4)(v 5)(v 6)(v 7)(v 8)))
 (scope:derives G(raw(scopes W)(v 9)))(shift:derives G(raw(shifts W)(v 10))):
 derives G(ArithmeticOffsetSubstitutionSetup.conditions(instance W Q R v)).
Proof.
 pose proof (ArithmeticRawStaticModels.ready G (completion W)(v 3)(compact_target(completion W))
  (v 4)(v 5)(v 6)(v 7)(v 8)c(reflexive _ _)compact) as inner.
 unfold ArithmeticOffsetSubstitutionSetup.conditions;apply and_intro;[exact s|].
 apply and_intro;[unfold ArithmeticOffsetShiftCoherenceSetup.conditions;repeat first[exact i|exact g|exact c|apply ArithmeticAdditionCancellation.extend_right|apply and_intro]|].
 repeat first[exact inner|exact scope|exact shift|exact dst|exact room|apply reflexive|apply ArithmeticDigitBounds.extend_left|apply and_intro].
Qed.

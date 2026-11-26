(** The syntactic spine class is closed under both operations in the
    price history. Each registered offset is opened at its own canonical
    finite checkers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticLiftedPassRows
 ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineSweep ArithmeticFusedOccurrenceCopySpineOffset
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineRegistered.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity. Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation offsets:=ArithmeticOffsetShiftProgram.model. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyOffsetEdge.size. Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Local Abbreviation pass:=ArithmeticLiftedPassRows.edge. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation carrier:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation eligible:=ArithmeticFusedOccurrenceCopySpineDemand.eligible.
Definition raw_table G W X(go:forall J f R,ext G J f->derives J(Le R(cap(Succ(rn f W))))->derives J(raw(rn f W)R(Succ(rn f W)))->derives J(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G W(Succ W))|]. eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition off_table G W R X(go:forall J f U,ext G J f->derives J(Le U(cap(Succ(rn f W))))->derives J(offsets(rn f W)(rn f R)(Succ(rn f W))U(Succ(rn f W)))->derives J(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact(ArithmeticOffsetShiftProgram.exists_model G W R(Succ W)(Succ W))|]. eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Theorem sweep G p q n t l u a(R:derives G(ready p q))(E:derives G(pass p n t l u a))(H:derives G(eligible p t)):derives G(eligible p u).
Proof. eapply(ArithmeticFusedOccurrenceCopySpineSweep.move G(carrier p)(box p)n t l u a);[do 3 eapply and_right;exact R|apply reflexive|exact E|exact H]. Qed.
Definition shift_observed G p k a t u R U(br:derives G(Le R(cap(Succ(size p)))))(bu:derives G(Le U(cap(Succ(size p)))))(rm:derives G(raw(size p)R(Succ(size p))))
 (om:derives G(offsets(size p)R(Succ(size p))U(Succ(size p))))(K:derives G(Le k(rank p)))(A:derives G(Le a(rank p)))(B:derives G(Le u(rank p)))
 (E:derives G(edge p k a t u))(H:derives G(eligible p t)):derives G(eligible p u).
Proof. eapply(ArithmeticFusedOccurrenceCopySpineOffset.move G(carrier p)(size p)R U k a t u om);[eapply transitive;[exact K|apply ArithmeticLiftedPassRows.rank_room]|eapply transitive;[exact A|apply ArithmeticLiftedPassRows.rank_room]|eapply transitive;[exact B|apply ArithmeticLiftedPassRows.rank_room]|exact(ArithmeticFusedOccurrenceCopyOffsetEdge.read G p k a t u R U br bu rm om E)|exact H]. Defined.
Theorem shift G p k a t u(K:derives G(Le k(rank p)))(A:derives G(Le a(rank p)))(B:derives G(Le u(rank p)))(E:derives G(edge p k a t u))(H:derives G(eligible p t)):derives G(eligible p u).
Proof.
 eapply(raw_table G(size p));intros J f R mv br rm;rewrite ArithmeticFusedOccurrenceCopySpineDemand.eligible_ren,ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in *.
 pose proof(mv _ E)as e;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in e;pose proof(mv _ H)as h;rewrite ArithmeticFusedOccurrenceCopySpineDemand.eligible_ren in h.
 eapply(off_table J(size(ren f p))R);intros J0 g U mv2 bu om;rewrite ArithmeticFusedOccurrenceCopySpineDemand.eligible_ren;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in bu,om.
 pose proof(mv2 _ rm)as v;rewrite ArithmeticCheckerFacts.model_rename in v;cbn [rename_term]in v;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in v.
 pose proof(mv2 _ br)as b;cbn [rename_formula rename_term]in b;unfold cap in b;cbn [rename_term]in b;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in b.
 eapply(shift_observed J0(ren g(ren f p))(rn g(rn f k))(rn g(rn f a))(rn g(rn f t))(rn g(rn f u))(rn g R)U b bu v om).
 - rewrite <-!ArithmeticUniformStampObservers.rank_ren;exact(mv2 _(mv _ K)).
 - rewrite <-!ArithmeticUniformStampObservers.rank_ren;exact(mv2 _(mv _ A)).
 - rewrite <-!ArithmeticUniformStampObservers.rank_ren;exact(mv2 _(mv _ B)).
 - pose proof(mv2 _ e)as operation;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in operation;exact operation.
 - pose proof(mv2 _ h)as seed;rewrite ArithmeticFusedOccurrenceCopySpineDemand.eligible_ren in seed;exact seed.
Qed.
End ArithmeticFusedOccurrenceCopySpineRegistered.
Print Assumptions ArithmeticFusedOccurrenceCopySpineRegistered.shift.
Print Assumptions ArithmeticFusedOccurrenceCopySpineRegistered.sweep.

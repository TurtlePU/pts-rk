(** Fixed-capacity reconstruction of applications and both binders. The
    rebuilt parent stamp is funded by the raw parent and its two children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankStampBudget ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticRankedLabelEnvelope ArithmeticRankedUniformObserver ArithmeticRankedSubstitutionNodeData ArithmeticStampCeilingRows ArithmeticUniformStampObservers.
Module ArithmeticUniformRankedNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation fits:=ArithmeticRankedLabelEnvelope.fits.
Local Abbreviation dom:=ArithmeticRankedLabelCeiling.domain.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation ceil:=ArithmeticUniformStampObservers.ceiling_size.
Definition pars (p:fs) i:=match i with 0=>rank p|1=>p 4|2=>p 3|_=>Succ(p 1) end.
Definition first (p:fs) k (s:fs):=row p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag k s).
Definition second (p:fs) k (s:fs):=row p (s 0) (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s).
Definition parent (p:fs) k (s:fs):=entry (pars p) (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k).
Definition scope (p:fs) k (s:fs):=ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [s 1;source k s].
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition envelope G p d n t l g h (M:derives G (models p)) (E:derives G (row p d n t l g h)):derives G (fits (p 0) t l).
Proof. eapply (ArithmeticRankedLabelEnvelope.bound G (rank p) (p 4) (p 3) (Succ(p 1)) (ceil p) (p 5) (p 0) d n t l g h);first [get E|get M]. Defined.
Definition node_fits G p b v s (M:derives G (models p)) (G0:derives G (Le (grade (shape b v) s) (p 0))) (D:derives G (Le (dom (shape b v) s) (p 0))) (L:derives G (first p (shape b v) s)) (R:derives G (second p (shape b v) s)):
 derives G (fits (p 0) (source (shape b v) s) (stamp (shape b v) s)).
Proof.
 pose proof (envelope _ p _ _ _ _ _ _ M L) as l;pose proof (envelope _ p _ _ _ _ _ _ M R) as r.
 destruct b,v;first [apply ArithmeticRankStampBudget.binder;assumption|apply ArithmeticRankStampBudget.application;assumption].
Defined.
Theorem rebuild G p b v s (M:derives G (models p)) (S:derives G (scope p (shape b v) s)) (D0:derives G (Le (s 0) (p 2))) (G0:derives G (Le (grade (shape b v) s) (p 0))) (D:derives G (Le (dom (shape b v) s) (p 0)))
 (T:derives G (constraints (shape b v) s)) (L:derives G (first p (shape b v) s)) (R:derives G (second p (shape b v) s)):
 derives G (And (parent p (shape b v) s) (act (p 5) (ceil p) (p 0) (source (shape b v) s) (stamp (shape b v) s))).
Proof.
 pose (k:=shape b v);pose (w:=ArithmeticRankedUniformObserver.scalar (p 0) (p 1) (p 2)).
 pose proof (node_fits G p b v s M G0 D L R) as f.
 pose (sb:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G (p 3) (Succ(p 1)) Scope [s 1;source k s] i S)).
 pose proof (ArithmeticRankedUniformObserver.numbers G (p 0) (p 1) (p 2) (source k s) (stamp k s) (sb 1) f) as prices.
 assert (m:derives G (parent p k s)).
 { eapply (ArithmeticRankedCompactRows.install G (pars p) k s w);[get M|apply reflexive|get prices|eapply transitive;[exact D0|get prices]|eapply transitive;[exact (sb 0)|get prices]|eapply transitive;[exact (sb 1)|get prices]|get prices|exact T|].
   unfold k;destruct b,v;split;first [eapply and_left;exact L|eapply and_left;exact R]. }
 apply and_intro;[exact m|].
 pose (bounds:=fun i=>ArithmeticRankedCompactRows.field G (pars p) (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k) i m).
 eapply (ArithmeticStampCeilingRows.install G (ceil p) (p 5) (p 0) k s);[get M| |exact G0|exact D|].
 - eapply (ArithmeticStampCeilingRows.pay G (Add (p 0) (rank p)));[apply reflexive|apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact (bounds 2)|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[exact (bounds 3)|apply ArithmeticDigitBounds.extend_left]].
 - unfold k;destruct b,v;apply and_intro;first [eapply and_left;eapply and_right;exact L|eapply and_left;eapply and_right;exact R].
Qed.
End ArithmeticUniformRankedNodes.
Print Assumptions ArithmeticUniformRankedNodes.rebuild.

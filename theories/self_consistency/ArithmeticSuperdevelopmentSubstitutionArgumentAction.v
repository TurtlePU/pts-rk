(** Shift a pair of different substituents in its original fixed argument
    graph. The arbitrary observed edge is first replayed from its scoped
    source in a compact graph, then weakened back into the argument graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySortCodeSyntax ArithmeticTypedSourceSuperReplayHeight ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionShift.
Module ArithmeticSuperdevelopmentSubstitutionArgumentAction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation Arg:=ArithmeticSuperdevelopmentSubstitutionArgument.entry.
Local Abbreviation HModels:=ArithmeticSuperdevelopmentSubstitutionShiftModels.settings.
Definition fuel (p:nat->term):=Add (p 13) (ArithmeticWorkerBodyRankOneResult.code (p 13)).
Definition shadow (p:nat->term) i:=match i with
 |0=>p 24|1=>p 25|2=>p 27|3=>Succ (p 26)|4=>p 28|5=>p 29|6=>p 6|7=>p 7|8=>p 22|9=>p 23|10=>p 20|11=>p 21|_=>p 26 end.
Definition edge (p:nat->term) n x y:=ArithmeticWorkerBodyParallelProgram.pass (p 20) (p 21) n x y.
Record settings G (p:nat->term):Type:=Setup {
 profile:ArithmeticSuperdevelopmentSubstitutionArgument.settings G p;
 weakening:HModels G (shadow p);
 replay_super:derives G (Le (ArithmeticTermTowerBounds.iterate 299 (fuel p)) (p 24));
 replay_raw:derives G (Le (ArithmeticTermTowerBounds.iterate 232 (fuel p)) (p 26));
 replay_scope:derives G (Le (ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit (fuel p))) (p 28))}.
Arguments profile {G p} _.
Arguments weakening {G p} _.
Definition bound G p n x (F:settings G p) (N:derives G (Le n (p 13))) (A:derives G (Arg p n x)):derives G (Le (Add n x) (fuel p)).
Proof. apply ArithmeticAdditionOrder.monotone;[exact N|exact (ArithmeticSuperdevelopmentSubstitutionArgument.price G p n x (profile F) A N)]. Defined.
Definition compact G p n x y (F:settings G p) (N:derives G (Le n (p 13))) (A:derives G (Arg p n x)) (P:derives G (edge p n x y)):
 derives G (ArithmeticSuperdevelopmentSubstitutionInduction.observed (shadow p) n x y).
Proof.
 pose proof (weakening F) as S;pose proof (profile F) as J.
 eapply (ArithmeticTypedSourceSuperReplayHeight.restrict G (p 20) (p 22) (p 23) (p 21) (p 24) (p 26) (p 27) (p 25) (p 4) (p 5) (fuel p) n x y).
 - exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.raw_model S).
 - exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.target_graph S).
 - exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.external_model _ _ S).
 - exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.source_graph S).
 - exact (replay_super G p F).
 - exact (replay_raw G p F).
 - exact (and_left _ _ _ (ArithmeticSuperdevelopmentSubstitutionArgument.models J)).
 - exact (bound G p n x F N A).
 - exact (and_left _ _ _ A).
 - exact P.
Defined.
Definition scope G p n x (F:settings G p) (N:derives G (Le n (p 13))) (A:derives G (Arg p n x)):
 derives G (ArithmeticSuperdevelopmentSubstitutionShiftSyntax.sc (shadow p) n x).
Proof.
 eapply (ArithmeticScopePolynomialRecovery.from_fields G (p 4) (p 5) (p 28) (p 29) (fuel p));[exact (and_left _ _ _ (ArithmeticSuperdevelopmentSubstitutionArgument.models (profile F)))|exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.scope_model (weakening F))|exact (replay_scope G p F)|exact (and_left _ _ _ A)|eapply transitive;[exact N|apply ArithmeticAdditionCancellation.extend_right]|].
 eapply transitive;[exact (ArithmeticSuperdevelopmentSubstitutionArgument.price G p n x (profile F) A N)|apply ArithmeticDigitBounds.extend_left].
Defined.
Theorem binder G p n x y a b (F:settings G p) (N:derives G (Le n (p 13))) (J:derives G (Le n (p 6)))
 (X:derives G (Arg p n x)) (Y:derives G (Arg p n y)) (P:derives G (edge p n x y))
 (A:derives G (ArithmeticSuperdevelopmentSubstitutionArgument.shifted p Zero x a)) (B:derives G (ArithmeticSuperdevelopmentSubstitutionArgument.shifted p Zero y b)):
 derives G (And (Arg p (Succ n) a) (And (Arg p (Succ n) b) (edge p (Succ n) a b))).
Proof.
 apply and_intro;[exact (ArithmeticSuperdevelopmentSubstitutionArgument.lift G p n Zero x a (profile F) X A J)|apply and_intro;[exact (ArithmeticSuperdevelopmentSubstitutionArgument.lift G p n Zero y b (profile F) Y B J)|]].
 exact (ArithmeticSuperdevelopmentSubstitutionShift.shift G (shadow p) n x y Zero a b (weakening F) (compact G p n x y F N X P) (scope G p n x F N X) (ArithmeticOrderDeductions.zero G n) A B).
Qed.
End ArithmeticSuperdevelopmentSubstitutionArgumentAction.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionArgumentAction.binder.

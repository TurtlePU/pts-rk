(** The joint tree supplies the actual source code allowance and the
    checker's context judgment. Their depth follows the source lookup
    prefix when the packet window chooses its normalized context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNaturalFunctionality ArithmeticSourcePremiseInduction ArithmeticSourceBinderCover.
Module ArithmeticSourceBetaGuard.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Definition cap (rich:bool) (e:nat->term) c:=if rich then Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0) else Eq Zero Zero.
Definition guard (rich:bool) (e:nat->term) c (p:nat->term):=if rich then
 And (cap true e c) (fact (e 1) (Succ(e 0)) Context [p 2;p 1]) else Eq Zero Zero.
Lemma guard_ren rich e c p f:rename_formula f (guard rich e c p)=guard rich (act f e)(rename_term f c)(act f p).
Proof. destruct rich;unfold guard,cap;cbn [rename_formula];[rewrite ArithmeticTermTowerBounds.iterate_rename,fact_rename|];reflexivity. Qed.
Definition introduce G rich e c p (W:derives G (cap rich e c)) (C:derives G (fact (e 1)(Succ(e 0)) Context [p 2;p 1])):derives G (guard rich e c p).
Proof. destruct rich;[apply and_intro;assumption|apply eq_reflexivity]. Defined.
Definition sample G rich e c p n D (M:derives G (model (e 0)(e 1)(Succ(e 0))))
 (H:derives G (guard rich e c p)) (N:derives G (fact (e 1)(Succ(e 0)) Natural [p 0;p 2]))
 (K:derives G (fact (e 1)(Succ(e 0)) Natural [p 0;n])):derives G (guard rich e c (ArithmeticSourceBinderCover.sample p n D)).
Proof. destruct rich;[|apply eq_reflexivity];apply and_intro;[exact (and_left _ _ _ H)|].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ H)];split;[exact (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ M N K)|split;[apply eq_reflexivity|exact tt]]. Defined.
End ArithmeticSourceBetaGuard.
Print Assumptions ArithmeticSourceBetaGuard.sample.

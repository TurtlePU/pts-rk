(** Forward readback without per-transition tower reservoirs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticReadbackCommonChain ArithmeticForwardState ArithmeticElementaryForwardSyntax
 ArithmeticElementaryForwardCapacity ArithmeticWitnessAssignments.
Module ArithmeticElementaryReadbackForwardSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.

(** f: W,R,N,H,S,n,t,c,v,j,u,destination B,U,Z,Q. *)
Definition seed (f:nat->term):=Add (f 0) (f 7).
Definition limit f:=ArithmeticElementaryForwardCapacity.limit (seed f).
Lemma limit_rename f rho : rename_term rho (limit f)=limit (fun z=>rename_term rho (f z)).
Proof. unfold limit;rewrite ArithmeticElementaryForwardCapacity.limit_rename;reflexivity. Qed.
Definition inputs (f:nat->term):=And
 (ArithmeticStandardChainSyntax.common (f 0) (f 1) (f 2) (f 3) (f 4))
 (And (ArithmeticReadbackCommonChain.result (f 0) (f 1) (f 2) (f 4) (f 5) (f 6) (f 7) (f 8))
 (And (fact (f 1) (Succ (f 0)) Scope [f 5;f 10])
 (ArithmeticStandardProgram.fact (f 0) (f 4) (f 5) (f 6) (f 9) (f 10)))).
Definition destination (f:nat->term):=And (model (f 11) (f 12) (Succ (f 11)))
 (And (ArithmeticNormalizedFacts.model (f 13) (f 12) (Succ (f 11)) (f 14) (Succ (f 13)))
 (And (Le (limit f) (f 11)) (Le (limit f) (f 13)))).
Definition result f:=ArithmeticElementaryForwardCapacity.result_at f (limit f).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula].
 rewrite (ArithmeticStandardChainSyntax.common_rename (f 0) (f 1) (f 2) (f 3) (f 4) rho).
 rewrite (ArithmeticReadbackCommonChain.result_rename (f 0) (f 1) (f 2) (f 4) (f 5) (f 6) (f 7) (f 8) rho).
 rewrite (fact_rename (f 1) (Succ (f 0)) Scope [f 5;f 10] rho).
 rewrite (ArithmeticStandardProgram.fact_rename (f 0) (f 4) (f 5) (f 6) (f 9) (f 10) rho);reflexivity. Qed.
Lemma destination_rename f rho : rename_formula rho (destination f)=destination (fun z=>rename_term rho (f z)).
Proof. unfold destination;cbn [rename_formula].
 rewrite (model_rename (f 11) (f 12) (Succ (f 11)) rho).
 rewrite (ArithmeticNormalizedFacts.model_rename (f 13) (f 12) (Succ (f 11)) (f 14) (Succ (f 13)) rho).
 cbn [rename_term];rewrite !limit_rename;reflexivity. Qed.
Lemma result_rename f rho : rename_formula rho (result f)=result (fun z=>rename_term rho (f z)).
Proof. unfold result;rewrite ArithmeticElementaryForwardCapacity.result_at_rename,limit_rename;reflexivity. Qed.
Definition parameters (f:nat->term) i z:=match z with 7=>i|_=>f z end.
End ArithmeticElementaryReadbackForwardSyntax.

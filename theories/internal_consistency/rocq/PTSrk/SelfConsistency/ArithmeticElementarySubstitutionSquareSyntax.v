(** Actual substitution/readback output with elementary destination guards. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticSubstitutionReadbackSquare ArithmeticCountedModelBounds ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Module ArithmeticElementarySubstitutionSquareSyntax.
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


(** f: W,R,Z,P,Q,K,S,n,t,v,u,z,x,c,y,destination B,U,V,T. *)
Definition bound (f:nat->term):=ArithmeticElementaryForwardCapacity.limit (Add (f 2) (f 13)).
Lemma bound_rename f rho : rename_term rho (bound f)=bound (fun z=>rename_term rho (f z)).
Proof. unfold bound;rewrite ArithmeticElementaryForwardCapacity.limit_rename;reflexivity. Qed.
Lemma bound_subst f sigma : subst_term sigma (bound f)=bound (fun z=>subst_term sigma (f z)).
Proof. unfold bound,ArithmeticElementaryForwardCapacity.limit;rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Definition destination (f:nat->term):=And (model (f 15) (f 16) (Succ (f 15)))
 (And (ArithmeticNormalizedFacts.model (f 17) (f 16) (Succ (f 15)) (f 18) (Succ (f 17)))
 (And (Le (bound f) (f 15)) (Le (bound f) (f 17)))).
Lemma destination_rename f rho : rename_formula rho (destination f)=destination (fun z=>rename_term rho (f z)).
Proof. unfold destination;cbn [rename_formula].
 rewrite (model_rename (f 15) (f 16) (Succ (f 15)) rho).
 rewrite (ArithmeticNormalizedFacts.model_rename (f 17) (f 16) (Succ (f 15)) (f 18) (Succ (f 17)) rho).
 cbn [rename_term];rewrite !bound_rename;reflexivity. Qed.
Definition inputs (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0)))
 (And (fact (f 1) (Succ (f 0)) Scope [Succ (f 7);f 9])
 (And (fact (f 1) (Succ (f 0)) Scope [f 7;f 11])
 (And (ArithmeticStandardChainSyntax.common (f 2) (f 3) (f 4) (f 5) (f 6))
 (And (ArithmeticReadbackCommonChain.result (f 2) (f 3) (f 4) (f 6) (f 7) (f 12) (f 13) (f 14))
 (And (fact (f 3) (Succ (f 2)) Substitute [Zero;f 10;f 8;f 12])
 (And (ArithmeticSubstitutionReadbackSquare.capacities (f 0) (f 2)) (destination f))))))).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula].
 rewrite (model_rename (f 0) (f 1) (Succ (f 0)) rho).
 rewrite (fact_rename (f 1) (Succ (f 0)) Scope [Succ (f 7);f 9] rho).
 rewrite (fact_rename (f 1) (Succ (f 0)) Scope [f 7;f 11] rho).
 rewrite (ArithmeticStandardChainSyntax.common_rename (f 2) (f 3) (f 4) (f 5) (f 6) rho).
 rewrite (ArithmeticReadbackCommonChain.result_rename (f 2) (f 3) (f 4) (f 6) (f 7) (f 12) (f 13) (f 14) rho).
 rewrite (fact_rename (f 3) (Succ (f 2)) Substitute [Zero;f 10;f 8;f 12] rho).
 rewrite ArithmeticSubstitutionReadbackSquare.capacities_rename,destination_rename;reflexivity. Qed.
Definition readback (f:nat->term) a:=BEx (bound f)
 (ArithmeticNormalizedFacts.fact (shift_term (f 18)) (Succ (shift_term (f 17))) ArithmeticNormalizedProgram.ReadN
 [shift_term (f 7);shift_term a;Var 0;shift_term (f 14)]).
Lemma readback_rename f a rho : rename_formula rho (readback f a)=readback (fun z=>rename_term rho (f z)) (rename_term rho a).
Proof. unfold readback,BEx;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename;cbn [rename_term map];rewrite !rename_shift,bound_rename;reflexivity. Qed.
Lemma readback_subst f a sigma : subst_formula sigma (readback f a)=readback (fun z=>subst_term sigma (f z)) (subst_term sigma a).
Proof. unfold readback,BEx,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite fact_subst;cbn [subst_term map];rewrite !lift_shift,bound_subst;reflexivity. Qed.
Definition answer (f:nat->term) a:=And (fact (f 3) (Succ (f 2)) Substitute [Zero;f 11;f 9;a])
 (And (fact (f 3) (Succ (f 2)) Scope [f 7;a]) (readback f a)).
Definition output (f:nat->term):=BEx (ArithmeticCountedModelBounds.sub (f 0))
 (answer (fun z=>shift_term (f z)) (Var 0)).
Lemma answer_rename f a rho : rename_formula rho (answer f a)=answer (fun z=>rename_term rho (f z)) (rename_term rho a).
Proof. unfold answer;cbn [rename_formula];rewrite fact_rename,fact_rename,readback_rename;reflexivity. Qed.
Lemma answer_subst f a sigma : subst_formula sigma (answer f a)=answer (fun z=>subst_term sigma (f z)) (subst_term sigma a).
Proof. unfold answer;cbn [subst_formula];rewrite fact_subst,fact_subst,readback_subst;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun z=>rename_term rho (f z)).
Proof. unfold output,BEx;cbn [rename_formula];rewrite answer_rename,rename_shift,ArithmeticCountedModelBounds.sub_rename.
 unfold answer,readback,bound;cbn beta;rewrite !rename_shift;reflexivity. Qed.
Lemma output_subst f sigma : subst_formula sigma (output f)=output (fun z=>subst_term sigma (f z)).
Proof. unfold output,BEx;cbn [subst_formula];rewrite answer_subst,lift_shift,ArithmeticCountedModelBounds.sub_subst.
 unfold answer,readback,bound;cbn beta;rewrite !lift_shift;reflexivity. Qed.
Definition introduce G f a (BA:derives G (Le a (ArithmeticCountedModelBounds.sub (f 0))))
 (HA:derives G (answer f a)) : derives G (output f).
Proof. apply (ex_intro _ _ a);cbn [inst subst_formula subst_term replace_zero];rewrite answer_subst,!instantiate_shift_term;cbn [subst_term replace_zero].
 rewrite ?instantiate_shift_term;apply and_intro;[exact BA|].
 unfold answer,readback,bound;cbn beta;rewrite !instantiate_shift_term;exact HA. Defined.
Definition forward (f:nat->term) a j z:=match z with
 |0=>f 2|1=>f 3|2=>f 4|3=>f 5|4=>f 6|5=>f 7|6=>f 12|7=>f 13|8=>f 14|9=>j|10=>a|11=>f 15|12=>f 16|13=>f 17|_=>f 18 end.
Definition original G f (HI:derives G (inputs f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. eapply and_left;do 0 eapply and_right;exact HI. Defined.
Definition body_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [Succ (f 7);f 9]).
Proof. eapply and_left;do 1 eapply and_right;exact HI. Defined.
Definition argument_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 7;f 11]).
Proof. eapply and_left;do 2 eapply and_right;exact HI. Defined.
Definition common G f (HI:derives G (inputs f)) : derives G (ArithmeticStandardChainSyntax.common (f 2) (f 3) (f 4) (f 5) (f 6)).
Proof. eapply and_left;do 3 eapply and_right;exact HI. Defined.
Definition source_readback G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.result (f 2) (f 3) (f 4) (f 6) (f 7) (f 12) (f 13) (f 14)).
Proof. eapply and_left;do 4 eapply and_right;exact HI. Defined.
Definition source_substitution G f (HI:derives G (inputs f)) : derives G (fact (f 3) (Succ (f 2)) Substitute [Zero;f 10;f 8;f 12]).
Proof. eapply and_left;do 5 eapply and_right;exact HI. Defined.
Definition capacity G f (HI:derives G (inputs f)) : derives G (ArithmeticSubstitutionReadbackSquare.capacities (f 0) (f 2)).
Proof. eapply and_left;do 6 eapply and_right;exact HI. Defined.
Definition destination_models G f (HI:derives G (inputs f)) : derives G (destination f).
Proof. do 7 eapply and_right;exact HI. Defined.
End ArithmeticElementarySubstitutionSquareSyntax.

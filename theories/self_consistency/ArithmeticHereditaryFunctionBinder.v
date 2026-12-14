(** Determinacy of binder replacement from the actual child invariants. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentShiftFunctionality.

Module ArithmeticHereditaryFunctionBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.ArithmeticHereditaryFunctionInvariant.
Definition binder_tag (lam:bool):=if lam then TLam else TPi.
Lemma binder_cases lam : replace_cases (binder_tag lam)=[replace_binder (binder_tag lam)].
Proof. destruct lam;reflexivity. Qed.
Lemma binder_size tg : local_count (body (replace_binder tg))=8.
Proof. destruct tg;reflexivity. Qed.
Definition binder_value G P lam r n E a b a' b' F v (HM:derives G (conditions P))
  (HA:derives G (replace_result P r n E a a'))
  (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;F]))
  (HB:derives G (replace_result P r (Succ n) (binary GExtend F (unary TVar (nc 0))) b b'))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary (binder_tag lam) a b;v])) :
  derives G (Eq (binary (binder_tag lam) a' b') v).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 8 (worker_bound P) G _ HA) as PA;unfold raise in PA;rewrite replace_result_rename in PA.
  pose proof (push 8 (worker_bound P) G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (push 8 (worker_bound P) G _ HB) as PB;unfold raise in PB;rewrite replace_result_rename,binary_rename,unary_rename in PB;cbn [rename_term] in PB.
  pose proof (replace_invert G (binder_tag lam) _ _ _ _ _ r n E (pair_term a b) v (worker_model G P HM) HF) as HV.
  rewrite binder_cases in HV;eapply run;[|exact HV];split;[|exact tt].
  unfold branch;rewrite binder_size;unfold raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;binary (binder_tag lam) a b;v] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;binary (binder_tag lam) a b;v] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;binary (binder_tag lam) a b;v] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;binary (binder_tag lam) a b;v] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;E;binary (binder_tag lam) a b;v] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;binary (binder_tag lam) a b;v]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RA;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;binary (binder_tag lam) a b;v]) 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RS;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;E;binary (binder_tag lam) a b;v]) 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RB end.
  rewrite binder_size in ER,EN,EE,ET,EV,RA,RS,RB;cbn [nth] in ER,EN,EE,ET,EV.
  unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as EA;pose proof (binary_second _ _ _ _ _ _ ET) as EB.
  match goal with |-derives ?C _=>
    assert (A2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;up 8 n;up 8 E;up 8 a;Var 5])) by
      (eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (replace_use C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (up 8 a) (up 8 a') (Var 5) (under _ _ _ PA) A2) as UA;
    assert (S2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot EnvShift) [up 8 E;Var 7])) by
      (eapply transport;[|exact RS];split;[exact EE|split;[apply eq_reflexivity|exact tt]]);
    pose proof (ArithmeticEnvironmentShiftFunctionality.shift_unique C _ _ _ _ (up 8 E) (up 8 F) (Var 7)
      (original_model C (up_parameters 8 P) (under _ _ _ PM)) (worker_model C (up_parameters 8 P) (under _ _ _ PM)) (under _ _ _ PS) S2) as US;
    assert (B2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace)
      [up 8 r;Succ (up 8 n);binary GExtend (up 8 F) (unary TVar (nc 0));up 8 b;Var 6])) by
      (eapply transport;[|exact RB];split;[exact ER|split;[apply successor;exact EN|split;[apply binary_equal;[apply symmetry;exact US|apply eq_reflexivity]|split;[exact EB|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (replace_use C (up_parameters 8 P) (up 8 r) (Succ (up 8 n)) (binary GExtend (up 8 F) (unary TVar (nc 0))) (up 8 b) (up 8 b') (Var 6) (under _ _ _ PB) B2) as UB end.
  eapply transitivity;[apply binary_equal;[exact UA|exact UB]|exact EV].
Defined.
End ArithmeticHereditaryFunctionBinder.
Print Assumptions ArithmeticHereditaryFunctionBinder.binder_value.

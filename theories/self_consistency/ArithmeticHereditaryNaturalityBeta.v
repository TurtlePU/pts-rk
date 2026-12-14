(** Beta naturality uses the cutoff-zero substitution component of the joint
    induction, with its body shift taken from the actual lambda Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityUse.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodeView.
Module ArithmeticHereditaryNaturalityBeta.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Definition beta_core G P r n t u v k c d z w (HM:derives G (conditions P))
 (HI:derives G (substitute_result P r Zero n t u v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n)) (HB:derives G (shifted P (Succ k) t d)) (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;Succ n;binary TLam c d;z;w])) : derives G (shifted P k v w).
Proof.
 pose proof (push 6 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substitute_result_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 6 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 6 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 6 (worker_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite shifted_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 6 (worker_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite shifted_rename in PHU.
 eapply run;[|exact (apply_invert G TLam _ _ _ _ _ (Succ r) (Succ n) (pair_term c d) z w (worker_model G P HM) HF)].
 split;[|exact tt].
 unfold branch,raise;rewrite shifted_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;Succ n;binary TLam c d;z;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;Succ n;binary TLam c d;z;w] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;Succ n;binary TLam c d;z;w] 2 eq_refl (here _ _)) as ET;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;Succ n;binary TLam c d;z;w] 3 eq_refl (here _ _)) as EU;
    pose proof (argument C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Apply)
      [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Succ r;Succ n;binary TLam c d;z;w] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C apply_beta (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Apply [Succ r;Succ n;binary TLam c d;z;w]) 0 (slot SubstituteForm) [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RS end.
  cbn [nth] in ER,EN,ET,EU,EV;unfold up in ET,ER;rewrite binary_rename in ET;cbn [rename_term] in ER.
  pose proof (imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _)) ER) as EA.
  pose proof (binary_second _ _ _ _ _ _ ET) as EB.
 match goal with |-derives ?C _=>
  assert (S2:derives C (fact (up 6 (worker_table P)) (Succ (up 6 (worker_bound P))) (slot SubstituteForm) [up 6 r;Zero;Succ (up 6 n);up 6 d;up 6 z;Var 5])) by
   (eapply transport;[|exact RS];split;[exact EA|split;[apply eq_reflexivity|split;[exact EN|split;[exact EB|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]]]);
  pose proof (ArithmeticHereditaryNaturalityUse.substitute_use C (up_parameters 6 P) (up 6 r) Zero (up 6 n) (up 6 t) (up 6 u) (up 6 v) (up 6 k) (up 6 d) (up 6 z) (Var 5)
   (under _ _ _ PHI) (under _ _ _ PBV) (under _ _ _ PHK) (eq_reflexivity C Zero) (under _ _ _ PHB) (under _ _ _ PHU) S2) as HV
 end.
 eapply transport;[|exact HV];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]].
Defined.
Definition beta_value G P r n a t u v k g z w (HM:derives G (conditions P))
 (HI:derives G (substitute_result P r Zero n t u v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n)) (HS:derives G (shifted P k (binary TLam a t) g)) (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;Succ n;g;z;w])) : derives G (shifted P k v w).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (completion_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substitute_result_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 2 (completion_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 2 (completion_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 2 (completion_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite shifted_rename in PHU.
 pose proof (push 2 (completion_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (ArithmeticShiftNodeView.node_view G LamNode (completion_bound P) (completion_table P) k a t g (completion_model G P HM) HS) as HV.
 unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite shifted_rename.
 eapply (beta_core _ (up_parameters 2 P) (up 2 r) (up 2 n) (up 2 t) (up 2 u) (up 2 v) (up 2 k) (Var 1) (Var 0) (up 2 z) (up 2 w));
  [apply under;exact PHM|apply under;exact PHI|apply under;exact PBV|apply under;exact PHK| |apply under;exact PHU|].
 - eapply and_right;eapply and_right;apply here.
 - eapply transport;[|apply under;exact PHF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
End ArithmeticHereditaryNaturalityBeta.
Print Assumptions ArithmeticHereditaryNaturalityBeta.beta_value.

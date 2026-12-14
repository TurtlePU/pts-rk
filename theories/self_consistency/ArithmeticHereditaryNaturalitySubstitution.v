(** Naturality at substitution cutoff zero, using actual Push alignment
    and the aligned replacement induction hypothesis. No intermediate replacement
    is presumed to succeed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticPushAlignment ArithmeticHereditaryFacts ArithmeticAdditionOrder ArithmeticHereditaryNaturalityUse.

Module ArithmeticHereditaryNaturalitySubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Definition substitution_value G P r m n t u v E k s z w (HM:derives G (conditions P))
 (HP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
 (HI:derives G (replace_result P r (Add m n) E t v))
 (BV:derives G (Le v (worker_bound P))) (HZ:derives G (Eq m Zero)) (HK:derives G (Le k n))
 (HS:derives G (shifted P (Succ k) t s)) (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;Succ n;s;z;w])) :
 derives G (shifted P k v w).
Proof.
 assert (P0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E])).
 { eapply transport;[|exact HP];split;[exact HZ|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (ES:derives G (Eq (Add m n) n)).
 { eapply transitivity;[apply addition;[exact HZ|apply eq_reflexivity]|apply ArithmeticAdditionOrder.left_zero]. }
 pose proof (replace_result_equal G P r (Add m n) E t v r n E t v (eq_reflexivity G r) ES (eq_reflexivity G E) (eq_reflexivity G t) (eq_reflexivity G v) HI) as I0.
 pose proof (push 7 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 7 (worker_bound P) G _ P0) as PP0;unfold raise in PP0;rewrite fact_rename in PP0;cbn [map rename_term] in PP0.
 pose proof (push 7 (worker_bound P) G _ I0) as PI0;unfold raise in PI0;rewrite replace_result_rename in PI0.
 pose proof (push 7 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV.
 pose proof (push 7 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 7 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 7 (worker_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite shifted_rename in PHU.
 eapply (ArithmeticHereditaryFacts.cases G SubstituteForm);[|exact (worker_model G P HM)|exact HF].
 split;[|exact tt].
 unfold branch,raise;rewrite shifted_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;Succ n;s;z;w] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;Succ n;s;z;w] 1 eq_refl (here _ _)) as EM;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;Succ n;s;z;w] 2 eq_refl (here _ _)) as EN;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;Succ n;s;z;w] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;Succ n;s;z;w] 4 eq_refl (here _ _)) as EU;
    pose proof (argument C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm)
      [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;Succ n;s;z;w] 5 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query SubstituteForm [r;Zero;Succ n;s;z;w]) 0 (slot Push) [Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RP;
    pose proof (recursive_premise C substitute_form (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query SubstituteForm [r;Zero;Succ n;s;z;w]) 1 (slot Replace) [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RR end.
  cbn [nth] in ER,EM,EN,ET,EU,EV.
 cbn [up rename_term] in EM,EN.
 match goal with |-derives ?C _=>
  assert (P2:derives C (fact (up 7 (worker_table P)) (Succ (up 7 (worker_bound P))) (slot Push) [Zero;Succ (up 7 n);up 7 z;Var 6])) by
   (eapply transport;[|exact RP];split;[exact EM|split;[exact EN|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]]);
  assert (SN:derives C (Eq (Add (Var 1) (Var 2)) (Succ (up 7 n)))) by
   (eapply transitivity;[apply addition;[exact EM|exact EN]|apply ArithmeticAdditionOrder.left_zero]);
  assert (R2:derives C (fact (up 7 (worker_table P)) (Succ (up 7 (worker_bound P))) (slot Replace) [up 7 r;Succ (up 7 n);Var 6;up 7 s;Var 5])) by
   (eapply transport;[|exact RR];split;[exact ER|split;[exact SN|split;[apply eq_reflexivity|split;[exact ET|split;[apply eq_reflexivity|exact tt]]]]]);
  pose proof (ArithmeticPushAlignment.at_zero C (base (up_parameters 7 P)) (up 7 k) (up 7 n) (up 7 u) (up 7 z) (up 7 E) (Var 6)
   (alignment_conditions C (up_parameters 7 P) (under _ _ _ PHM)) (zero_guard C (up_parameters 7 P) (under _ _ _ PHM))
   (under _ _ _ PHK) (under _ _ _ PHU) (under _ _ _ PP0) P2) as HA;
  pose proof (ArithmeticHereditaryNaturalityUse.aligned_use C (up_parameters 7 P) (up 7 r) (up 7 n) (up 7 E) (up 7 t) (up 7 v) (up 7 k) (Var 6) (up 7 s) (Var 5)
   (under _ _ _ PI0) (under _ _ _ PBV) (under _ _ _ PHK) HA (under _ _ _ PHS) R2) as HV
 end.
 eapply transport;[|exact HV];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]].
Defined.
End ArithmeticHereditaryNaturalitySubstitution.
Print Assumptions ArithmeticHereditaryNaturalitySubstitution.substitution_value.

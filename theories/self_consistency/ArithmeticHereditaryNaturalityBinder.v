(** One binder proof for both replacement modes, retaining both annotations
    and constructing the lifted environment relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticShiftConstructors.

Module ArithmeticHereditaryNaturalityBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Definition binder_tag (lam:bool):=if lam then TLam else TPi.
Lemma binder_cases lam : replace_cases (binder_tag lam)=[replace_binder (binder_tag lam)].
Proof. destruct lam;reflexivity. Qed.
Lemma binder_size tg : local_count (body (replace_binder tg))=8.
Proof. destruct tg;reflexivity. Qed.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode.
Definition binder_value G P mode lam r n E X a b a' b' k F c d v (HM:derives G (conditions P))
 (HA:derives G (replace_result P r n E a a'))
 (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (HB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (BV:derives G (Le (binary (binder_tag lam) a' b') (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (HK:derives G (Le k n))
 (HE:derives G (environment mode P k E F))
 (HC:derives G (input mode P k a c)) (HD:derives G (input mode P (Succ k) b d))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;binary (binder_tag lam) c d;v])) :
 derives G (shifted P k (binary (binder_tag lam) a' b') v).
Proof.
 pose proof (worker_field G P Replace [r;Succ n;F;binary (binder_tag lam) c d;v] 4 HF) as BT.
 assert (BA:derives G (Le a' (worker_bound P))) by (eapply transitive;[apply forget_successor,first_bound|exact BV]).
 assert (BB:derives G (Le b' (worker_bound P))) by (eapply transitive;[apply forget_successor,second_bound|exact BV]).
 pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 8 (worker_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite replace_result_rename in PHA.
 pose proof (push 8 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map] in PHS.
 pose proof (push 8 (worker_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite replace_result_rename,lifted_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 8 (worker_bound P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV;rewrite binary_rename in PBV.
 pose proof (push 8 (worker_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX;rewrite lifted_rename in PBX.
 pose proof (push 8 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (push 8 (worker_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite environment_rename in PHE.
 pose proof (push 8 (worker_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite input_rename in PHC.
 pose proof (push 8 (worker_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite input_rename in PHD;cbn [rename_term] in PHD.
 pose proof (push 8 (worker_bound P) G _ BT) as PBT;unfold raise in PBT;cbn [rename_formula] in PBT.
 pose proof (push 8 (worker_bound P) G _ BA) as PBA;unfold raise in PBA;cbn [rename_formula] in PBA.
 pose proof (push 8 (worker_bound P) G _ BB) as PBB;unfold raise in PBB;cbn [rename_formula] in PBB.
 pose proof (replace_invert G (binder_tag lam) _ _ _ _ _ r (Succ n) F (pair_term c d) v (worker_model G P HM) HF) as HV.
 rewrite binder_cases in HV;eapply run;[|exact HV];split;[|exact tt].
 unfold branch;rewrite binder_size;unfold raise;rewrite shifted_rename,binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;Succ n;F;binary (binder_tag lam) c d;v] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;Succ n;F;binary (binder_tag lam) c d;v] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;Succ n;F;binary (binder_tag lam) c d;v] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;Succ n;F;binary (binder_tag lam) c d;v] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;Succ n;F;binary (binder_tag lam) c d;v] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;Succ n;F;binary (binder_tag lam) c d;v]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RA;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;Succ n;F;binary (binder_tag lam) c d;v]) 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RS;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;Succ n;F;binary (binder_tag lam) c d;v]) 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RB end.
  rewrite binder_size in ER,EN,EE,ET,EV,RA,RS,RB;cbn [nth] in ER,EN,EE,ET,EV.
  unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as EA;pose proof (binary_second _ _ _ _ _ _ ET) as EB.
 match goal with |-derives ?C _=>
  assert (A2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;Succ (up 8 n);up 8 F;up 8 c;Var 5])) by
   (eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]]]);
  assert (S2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot EnvShift) [up 8 F;Var 7])) by
   (eapply transport;[|exact RS];split;[exact EE|split;[apply eq_reflexivity|exact tt]]);
  assert (B2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot Replace) [up 8 r;Succ (Succ (up 8 n));lifted (Var 7);up 8 d;Var 6])) by
   (eapply transport;[|exact RB];split;[exact ER|split;[apply successor;exact EN|split;[apply eq_reflexivity|split;[exact EB|split;[apply eq_reflexivity|exact tt]]]]]);
  pose proof (replacement_use C mode (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (up 8 a) (up 8 a') (up 8 k) (up 8 F) (up 8 c) (Var 5)
   (under _ _ _ PHA) (under _ _ _ PBA) (under _ _ _ PHK) (under _ _ _ PHE) (under _ _ _ PHC) A2) as UA;
  assert (BK:derives C (Le (Succ (Succ (up 8 k))) (up 8 (worker_bound P)))) by
   (eapply transitive;[apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone,ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;apply under;exact PHK|exact (worker_field C (up_parameters 8 P) Replace _ 1 B2)]);
  pose proof (environment_lift C mode (up_parameters 8 P) (up 8 k) (up 8 E) (up 8 F) (up 8 X) (Var 7)
   (under _ _ _ PHM) BK (under _ _ _ PBX) (worker_field C (up_parameters 8 P) Replace _ 2 B2) (under _ _ _ PHE) (under _ _ _ PHS) S2) as EL;
  assert (KS:derives C (Le (Succ (up 8 k)) (Succ (up 8 n)))) by
   (apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;apply under;exact PHK);
  pose proof (replacement_use C mode (up_parameters 8 P) (up 8 r) (Succ (up 8 n)) (lifted (up 8 X)) (up 8 b) (up 8 b') (Succ (up 8 k)) (lifted (Var 7)) (up 8 d) (Var 6)
   (under _ _ _ PHB) (under _ _ _ PBB) KS EL (under _ _ _ PHD) B2) as UB;
  assert (BT2:derives C (Le (binary (binder_tag lam) (Var 5) (Var 6)) (up 8 (worker_bound P)))) by
   (eapply left_equality;[apply symmetry;exact EV|apply under;exact PBT])
 end.
 eapply (transport _ _ _ _ [up 8 k;binary (binder_tag lam) (up 8 a') (up 8 b');binary (binder_tag lam) (Var 5) (Var 6)]);[|].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]].
 - destruct lam;[eapply (ArithmeticShiftConstructors.node _ LamNode)|eapply (ArithmeticShiftConstructors.node _ PiNode)];try exact UA;try exact UB.
   + eapply completion_model;apply under;exact PHM.
   + eapply (shift_bound _ (up_parameters 8 P));[apply under;exact PHM|apply forget_successor,forget_successor;exact BK|apply under;exact PBV|exact BT2].
   + eapply completion_model;apply under;exact PHM.
   + eapply (shift_bound _ (up_parameters 8 P));[apply under;exact PHM|apply forget_successor,forget_successor;exact BK|apply under;exact PBV|exact BT2].
Defined.
End ArithmeticHereditaryNaturalityBinder.
Print Assumptions ArithmeticHereditaryNaturalityBinder.binder_value.

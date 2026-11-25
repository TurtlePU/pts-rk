(** The binder coherence case retains the annotation, shifts both actual
    environments, and derives the lifted insertion from the two body facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations ArithmeticHereditaryFunctionBinder.
Module ArithmeticReplaceShiftBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftOperations.ArithmeticReplaceShiftOperations.
Definition binder_tag:=ArithmeticHereditaryFunctionBinder.binder_tag.
Lemma binder_cases lam : replace_cases (binder_tag lam)=[replace_binder (binder_tag lam)].
Proof. destruct lam;reflexivity. Qed.
Lemma binder_size tg : local_count (body (replace_binder tg))=8.
Proof. destruct tg;reflexivity. Qed.
Definition binder_value G P lam r n E F a b a' b' X k s t v (HM:derives G (conditions P))
  (IA:derives G (at_code P a)) (IB:derives G (at_code P b))
  (HA:derives G (replace P r n E a a'))
  (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
  (HB:derives G (replace P r (Succ n) (binary GExtend X (unary TVar (nc 0))) b b'))
  (SA:derives G (shifted P k a s)) (SB:derives G (shifted P (Succ k) b t))
  (HI:derives G (inserted P k E F))
  (HT:derives G (replace P r n F (binary (binder_tag lam) s t) v)) :
  derives G (Eq (binary (binder_tag lam) a' b') v).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
  pose proof (push 8 (worker_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite at_rename in PIA.
  pose proof (push 8 (worker_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite at_rename in PIB.
  pose proof (push 8 (worker_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite replace_rename in PHA.
  pose proof (push 8 (worker_bound P) G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map] in PHX.
  pose proof (push 8 (worker_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite replace_rename,binary_rename,unary_rename in PHB;cbn [rename_term] in PHB.
  pose proof (push 8 (worker_bound P) G _ SA) as PSA;unfold raise in PSA;rewrite shifted_rename in PSA.
  pose proof (push 8 (worker_bound P) G _ SB) as PSB;unfold raise in PSB;rewrite shifted_rename in PSB;cbn [rename_term] in PSB.
  pose proof (push 8 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
  pose proof (replace_invert G (binder_tag lam) _ _ _ _ _ r n F (pair_term s t) v (worker_model G P HM) HT) as HV.
  rewrite binder_cases in HV;eapply run;[|exact HV];split;[|exact tt].
  unfold branch;rewrite binder_size;unfold raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;F;binary (binder_tag lam) s t;v] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;F;binary (binder_tag lam) s t;v] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;F;binary (binder_tag lam) s t;v] 2 eq_refl (here _ _)) as EF;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;F;binary (binder_tag lam) s t;v] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot Replace)
      [Var 0;Var 1;Var 2;binary (binder_tag lam) (Var 3) (Var 4);binary (binder_tag lam) (Var 5) (Var 6)] [r;n;F;binary (binder_tag lam) s t;v] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;F;binary (binder_tag lam) s t;v]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RA;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;F;binary (binder_tag lam) s t;v]) 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RS;
    pose proof (recursive_premise C (replace_binder (binder_tag lam)) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
      (query Replace [r;n;F;binary (binder_tag lam) s t;v]) 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RB end.
  rewrite binder_size in ER,EN,EF,ET,EV,RA,RS,RB;cbn [nth] in ER,EN,EF,ET,EV.
  unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as ES;pose proof (binary_second _ _ _ _ _ _ ET) as EB.
  match goal with |-derives ?C _=>
    assert (A2:derives C (replace (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 F) (up 8 s) (Var 5))) by
      (eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[exact EF|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (use_at C (up_parameters 8 P) (up 8 a) (up 8 r) (up 8 n) (up 8 E) (up 8 a') (up 8 k) (up 8 F) (up 8 s) (Var 5)
      (under _ _ _ PHM) (under _ _ _ PIA) (under _ _ _ PHA) (under _ _ _ PSA) (under _ _ _ PHI) A2) as UA;
    assert (S2:derives C (fact (up 8 (worker_table P)) (Succ (up 8 (worker_bound P))) (slot EnvShift) [up 8 F;Var 7])) by
      (eapply transport;[|exact RS];split;[exact EF|split;[apply eq_reflexivity|exact tt]]);
    assert (B2:derives C (replace (up_parameters 8 P) (up 8 r) (Succ (up 8 n)) (binary GExtend (Var 7) (unary TVar (nc 0))) (up 8 t) (Var 6))) by
      (eapply transport;[|exact RB];split;[exact ER|split;[apply successor;exact EN|split;[apply eq_reflexivity|split;[exact EB|split;[apply eq_reflexivity|exact tt]]]]]);
    pose proof (lifted_insertion C (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 k) (up 8 E) (up 8 F) (up 8 X) (Var 7)
      (up 8 b) (up 8 b') (up 8 t) (Var 6) (under _ _ _ PHM) (under _ _ _ PHI) (under _ _ _ PHX) S2
      (under _ _ _ PSB) (under _ _ _ PHB) B2) as IL;
    pose proof (use_at C (up_parameters 8 P) (up 8 b) (up 8 r) (Succ (up 8 n)) (binary GExtend (up 8 X) (unary TVar (nc 0)))
      (up 8 b') (Succ (up 8 k)) (binary GExtend (Var 7) (unary TVar (nc 0))) (up 8 t) (Var 6)
      (under _ _ _ PHM) (under _ _ _ PIB) (under _ _ _ PHB) (under _ _ _ PSB) IL B2) as UB end.
  eapply transitivity;[apply binary_equal;[exact UA|exact UB]|exact EV].
Defined.
End ArithmeticReplaceShiftBinder.
Print Assumptions ArithmeticReplaceShiftBinder.binder_value.

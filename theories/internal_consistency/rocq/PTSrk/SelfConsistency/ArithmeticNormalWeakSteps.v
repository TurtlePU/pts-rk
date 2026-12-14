(** The two weak-target clauses contradict normality. Beta would require an
    atomic lambda; function reduction descends to a strict atomic subterm. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticNormalInversion ArithmeticNormalViews
  ArithmeticNormalAtomicView ArithmeticNormalReadSyntax.
Module ArithmeticNormalWeakSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticNormalReadSyntax.ArithmeticNormalReadSyntax.
Definition application_atomic G normal V R m T n f u (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;binary TApp f u])) :
  derives G (fact T (Succ V) AtomicNormal [n;binary TApp f u]).
Proof. destruct normal;[eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact HM|exact HF]|exact HF]. Defined.
Definition clause (contract:bool):=if contract then target_beta else target_function.
Definition locals (contract:bool):=if contract then 7 else 5.
Definition function (contract:bool):=if contract then binary TLam (Var 1) (Var 2) else Var 1.
Definition operand (contract:bool):=if contract then Var 3 else Var 2.
Definition certificate (contract:bool):=if contract then binary SContract (Var 4) (Var 5) else unary SAppLeft (Var 3).
Definition output (contract:bool):=if contract then Var 6 else binary TApp (Var 4) (Var 2).
Definition arguments contract:=[Var 0;binary TApp (function contract) (operand contract);certificate contract;output contract].
Lemma local_size contract : local_count (body (clause contract))=locals contract.
Proof. destruct contract;reflexivity. Qed.
Lemma head_exact contract : head (body (clause contract))=query WeakTarget (arguments contract).
Proof. destruct contract;reflexivity. Qed.
Definition clause_step G contract normal V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property WeakExclusion V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t])) :
  branch (clause contract) G V R m T (Succ V) (query WeakTarget [n;t;d;u]) Bot.
Proof.
  set (j:=locals contract).
  pose proof (push j V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push j V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push j V G _ HF) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch;rewrite local_size;fold j.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause contract) R m T (Succ V) (slot WeakTarget) (arguments contract)
      [n;t;d;u] 0 (head_exact contract) (here _ _)) as Hscope;
    pose proof (argument C (clause contract) R m T (Succ V) (slot WeakTarget) (arguments contract)
      [n;t;d;u] 1 (head_exact contract) (here _ _)) as HI
  end.
  cbn [arguments nth] in Hscope,HI;rewrite local_size in Hscope,HI;fold j in Hscope,HI.
  match goal with |-derives ?C _=>assert (Hatomic:derives C (fact (up j T) (Succ (up j V)) AtomicNormal
    [Var 0;binary TApp (function contract) (operand contract)])) by
    (eapply (application_atomic _ normal);[apply under;exact Hmodel|eapply transport;[|apply under;exact Hnormal];
      split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|exact tt]]]);
    pose proof (and_left _ _ _ (ArithmeticNormalViews.node_children C AppNode (up j V) (up j R) (up j m)
      (up j T) (Succ (up j V)) (Var 0) (function contract) (operand contract) (under _ _ _ Hmodel) Hatomic)) as Hchild
  end.
  destruct contract.
  - eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact Hmodel|exact Hchild].
  - eapply (use_at _ WeakExclusion false).
    + eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
    + exact Hchild.
    + exact (recursive_premise _ target_function R m T (Succ V) (query WeakTarget [n;t;d;u]) 0 (slot WeakTarget)
        [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
End ArithmeticNormalWeakSteps.
Print Assumptions ArithmeticNormalWeakSteps.application_atomic.
Print Assumptions ArithmeticNormalWeakSteps.clause_step.

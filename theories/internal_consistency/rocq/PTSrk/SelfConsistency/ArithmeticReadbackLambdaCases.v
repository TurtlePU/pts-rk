(** On a literal lambda input, normal readback can only use its lambda clause.
    Atomic and expansion clauses are refuted using proved constructor views. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion.
Module ArithmeticReadbackLambdaCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion.ArithmeticNormalizedInversion.
Definition clause (expand:bool):=if expand then read_expand else read_atomic.
Definition child_op (expand:bool):=if expand then WeakTarget else ReadA.
Definition child_output (expand:bool):=if expand then Var 5 else Var 3.
Definition arguments (expand:bool):=if expand then
  [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]
  else [Var 0;Var 1;unary CVar (Var 2);Var 3].
Lemma head_exact expand : head (body (clause expand))=query ReadN (arguments expand).
Proof. destruct expand;reflexivity. Qed.
Definition child G expand R m T n t (HC:derives G (matrix (clause expand) R m T n t)) :
  derives G (ArithmeticNormalizedFacts.fact (up (local_count (body (clause expand))) T)
    (up (local_count (body (clause expand))) n) (child_op expand) [Var 0;Var 1;Var 2;child_output expand]).
Proof. destruct expand;
  lazymatch type of HC with derives _ (matrix ?r _ _ _ _ _) =>
    lazymatch goal with |-derives _ (ArithmeticNormalizedFacts.fact _ _ ?op ?args) =>
      exact (recursive_premise G r R m T n t 0 (slot op) args ltac:(cbn;lia) eq_refl HC)
    end
  end. Defined.
Definition no_lambda G expand V R m T n k a b d u (HM:derives G (model V R m T n))
  (HF:derives G (ArithmeticNormalizedFacts.fact T n (child_op expand) [k;binary TLam a b;d;u])) : derives G Bot.
Proof. destruct expand;[eapply weak_no_lambda|eapply atomic_no_lambda];[exact HM|exact HF|exact HM|exact HF]. Defined.
Definition rejects G expand V R m T n k a b e v B (HM:derives G (model V R m T n)) :
  branch (clause expand) G V R m T n (query ReadN [k;binary TLam a b;e;v]) B.
Proof.
  pose proof (push (local_count (body (clause expand))) V G _ HM) as Hmodel;
    unfold raise in Hmodel;rewrite model_rename in Hmodel.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause expand) R m T n (slot ReadN) (arguments expand)
      [k;binary TLam a b;e;v] 1 (head_exact expand) (here _ _)) as HI;
    pose proof (child C expand R m T n (query ReadN [k;binary TLam a b;e;v]) (here _ _)) as HS
  end.
  assert (EF:nth 1 (arguments expand) Zero=Var 1) by (destruct expand;reflexivity).
  rewrite EF in HI;cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  eapply (no_lambda _ expand);[apply under;exact Hmodel|].
  eapply transport;[|exact HS].
  split;[apply eq_reflexivity|split;[exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticReadbackLambdaCases.
Print Assumptions ArithmeticReadbackLambdaCases.rejects.

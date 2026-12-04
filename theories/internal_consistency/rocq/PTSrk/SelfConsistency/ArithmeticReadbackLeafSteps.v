(** Sort and variable atomic readbacks copy their literal input. The same
    constructor-pruned EA proof handles both leaves. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion.
Module ArithmeticReadbackLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion.
Definition tag (variable:bool):=if variable then TVar else TSort.
Definition clause (variable:bool):=if variable then read_variable else read_sort.
Definition arguments variable:=[Var 0;unary (tag variable) (Var 1);atom (tag variable);unary (tag variable) (Var 1)].
Lemma head_exact variable : head (body (clause variable))=query ReadA (arguments variable).
Proof. destruct variable;reflexivity. Qed.
Lemma local_size variable : local_count (body (clause variable))=2.
Proof. destruct variable;reflexivity. Qed.
Definition copied G variable V R m T n k t d v : branch (clause variable) G V R m T n
  (query ReadA [k;t;d;v]) (Eq t v).
Proof.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) R m T n (slot ReadA) (arguments variable)
      [k;t;d;v] 1 (head_exact variable) (here _ _)) as HI;
    pose proof (argument C (clause variable) R m T n (slot ReadA) (arguments variable)
      [k;t;d;v] 3 (head_exact variable) (here _ _)) as HO
  end.
  eapply transitivity;[apply symmetry;exact HI|exact HO].
Defined.
Definition value G variable V R m T n k a d v (HM:derives G (model V R m T n))
  (HF:derives G (ArithmeticNormalizedFacts.fact T n ReadA [k;unary (tag variable) a;d;v])) :
  derives G (Eq (unary (tag variable) a) v).
Proof.
  pose proof (atomic_invert G (tag variable) V R m T n k a d v HM HF) as H.
  assert (E:atomic_cases (tag variable)=[clause variable]) by (destruct variable;reflexivity).
  rewrite E in H;eapply run;[|exact H].
  split;[apply copied|exact tt].
Defined.
Definition leaf_step G variable V R m T k t d e u v (HM:derives G (model V R m T (Succ V)))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;t;e;v])) :
  branch (clause variable) G V R m T (Succ V) (query ReadA [k;t;d;u]) (Eq u v).
Proof.
  pose proof (push 2 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) R m T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;u] 1 (head_exact variable) (here _ _)) as HI;
    pose proof (argument C (clause variable) R m T (Succ V) (slot ReadA) (arguments variable)
      [k;t;d;u] 3 (head_exact variable) (here _ _)) as HO
  end.
  cbn [arguments nth] in HI,HO;rewrite local_size in HI,HO.
  eapply transitivity;[apply symmetry;exact HO|].
  eapply value;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hother].
  split;[apply eq_reflexivity|split;[apply symmetry;exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticReadbackLeafSteps.
Print Assumptions ArithmeticReadbackLeafSteps.value.
Print Assumptions ArithmeticReadbackLeafSteps.leaf_step.

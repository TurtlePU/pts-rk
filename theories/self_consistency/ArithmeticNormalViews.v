(** Actual EA recovery of normal-form children and original leaf scope
    guards. Constructor inversion preserves the literal bounded clauses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticNormalConstructors ArithmeticNormalInversion.
Module ArithmeticNormalViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticNormalConstructors.ArithmeticNormalConstructors ArithmeticNormalInversion.ArithmeticNormalInversion.
Definition children q T h n a b:=And (fact T h (normal_op (first_normal q)) [n;a]) (fact T h Normal [next q n;b]).
Lemma children_rename q T h n a b f : rename_formula f (children q T h n a b)=
  children q (rename_term f T) (rename_term f h) (rename_term f n) (rename_term f a) (rename_term f b).
Proof. unfold children;cbn [rename_formula];rewrite !fact_rename;cbn [map];rewrite next_rename;reflexivity. Qed.
Lemma node_size q : local_count (body (node_clause q))=3.
Proof. destruct q;reflexivity. Qed.
Definition node_branch G q V R m T h n a b :
  branch (node_clause q) G V R m T h (query (normal_op (normal q)) [n;binary (tag q) a b]) (children q T h n a b).
Proof.
  unfold branch;rewrite node_size;unfold raise;rewrite children_rename.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx (node_clause q) R m T h (slot (normal_op (normal q)))
      [Var 0;binary (tag q) (Var 1) (Var 2)] [n;binary (tag q) a b] 0 ltac:(destruct q;reflexivity) (here _ _)) as Hscope;
    pose proof (argument Ctx (node_clause q) R m T h (slot (normal_op (normal q)))
      [Var 0;binary (tag q) (Var 1) (Var 2)] [n;binary (tag q) a b] 1 ltac:(destruct q;reflexivity) (here _ _)) as HI;
    pose proof (recursive_premise Ctx (node_clause q) R m T h (query (normal_op (normal q)) [n;binary (tag q) a b])
      0 (slot (normal_op (first_normal q))) [Var 0;Var 1] ltac:(destruct q;cbn;lia)
      ltac:(destruct q;reflexivity) (here _ _)) as HS1;
    pose proof (recursive_premise Ctx (node_clause q) R m T h (query (normal_op (normal q)) [n;binary (tag q) a b])
      1 (slot Normal) [next q (Var 0);Var 2] ltac:(destruct q;cbn;lia)
      ltac:(destruct q;reflexivity) (here _ _)) as HS2
  end.
  cbn [nth] in Hscope,HI;rewrite node_size in Hscope,HI,HS1,HS2;unfold up in HI;rewrite binary_rename in HI.
  apply and_intro.
  - eapply transport;[|exact HS1].
    split;[exact Hscope|split;[eapply binary_first;exact HI|exact tt]].
  - eapply transport;[|exact HS2].
    split;[apply next_equal;exact Hscope|split;[eapply binary_second;exact HI|exact tt]].
Defined.
Definition lambda_atomic_impossible G V R m T h n a b B (HM:derives G (model V R m T h)) :
  branch normal_atomic G V R m T h (query Normal [n;binary TLam a b]) B.
Proof.
  pose proof (push 2 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  unfold branch;apply false_elim.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx normal_atomic R m T h (slot Normal) [Var 0;Var 1] [n;binary TLam a b]
      1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise Ctx normal_atomic R m T h (query Normal [n;binary TLam a b])
      0 (slot AtomicNormal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  eapply atomic_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|exact HS].
  split;[apply eq_reflexivity|split;[exact HI|exact tt]].
Defined.
Definition node_children G q V R m T h n a b (HM:derives G (model V R m T h))
  (HF:derives G (fact T h (normal_op (normal q)) [n;binary (tag q) a b])) :
  derives G (children q T h n a b).
Proof.
  destruct q.
  - eapply run;[|exact (atomic_invert G TPi V R m T h n _ HM HF)].
    split;[exact (node_branch G PiNode V R m T h n a b)|exact tt].
  - eapply cases;[|exact HM|exact HF].
    split;[exact (lambda_atomic_impossible G V R m T h n a b _ HM)|].
    split;[exact (node_branch G LamNode V R m T h n a b)|exact tt].
  - eapply run;[|exact (atomic_invert G TApp V R m T h n _ HM HF)].
    split;[exact (node_branch G AppNode V R m T h n a b)|exact tt].
Defined.
Lemma leaf_size variable : local_count (body (leaf_clause variable))=2.
Proof. destruct variable;reflexivity. Qed.
Definition leaf_branch G variable V R m T h n a :
  branch (leaf_clause variable) G V R m T h (query AtomicNormal [n;unary (leaf_tag variable) a])
    (ArithmeticCheckerFacts.fact R m Scope [n;unary (leaf_tag variable) a]).
Proof.
  unfold branch;rewrite leaf_size;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map];rewrite unary_rename.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx (leaf_clause variable) R m T h (slot AtomicNormal)
      [Var 0;unary (leaf_tag variable) (Var 1)] [n;unary (leaf_tag variable) a] 0
      ltac:(destruct variable;reflexivity) (here _ _)) as Hscope;
    pose proof (argument Ctx (leaf_clause variable) R m T h (slot AtomicNormal)
      [Var 0;unary (leaf_tag variable) (Var 1)] [n;unary (leaf_tag variable) a] 1
      ltac:(destruct variable;reflexivity) (here _ _)) as HI;
    pose proof (external_premise Ctx (leaf_clause variable) R m T h (query AtomicNormal [n;unary (leaf_tag variable) a])
      0 Scope [Var 0;unary (leaf_tag variable) (Var 1)] ltac:(destruct variable;cbn;lia)
      ltac:(destruct variable;reflexivity) (here _ _)) as HS
  end.
  cbn [nth] in Hscope,HI;rewrite leaf_size in Hscope,HI,HS;unfold up in HI;rewrite unary_rename in HI.
  eapply transport;[|exact HS].
  split;[exact Hscope|split;[exact HI|exact tt]].
Defined.
Definition leaf_scope G variable V R m T h n a (HM:derives G (model V R m T h))
  (HF:derives G (fact T h AtomicNormal [n;unary (leaf_tag variable) a])) :
  derives G (ArithmeticCheckerFacts.fact R m Scope [n;unary (leaf_tag variable) a]).
Proof.
  pose proof (atomic_invert G (leaf_tag variable) V R m T h n a HM HF) as H.
  assert (E:atomic_cases (leaf_tag variable)=[leaf_clause variable]) by (destruct variable;reflexivity).
  rewrite E in H;eapply run;[|exact H].
  split;[apply leaf_branch|exact tt].
Defined.
End ArithmeticNormalViews.
Print Assumptions ArithmeticNormalViews.node_children.
Print Assumptions ArithmeticNormalViews.leaf_scope.

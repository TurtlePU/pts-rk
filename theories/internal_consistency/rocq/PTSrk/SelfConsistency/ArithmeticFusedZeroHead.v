(** Reconstruct the neutral Apply branch for a normal raw application.
    The normal and hereditary observers are the same terminal parameters. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryConstructors
 ArithmeticAtomicApplyConstruction ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.
Module ArithmeticFusedZeroHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Notation source_clause:=ArithmeticAtomicApplyConstruction.source_clause.
Local Notation shape:=ArithmeticAtomicApplyConstruction.shape.
Local Notation count:=ArithmeticAtomicApplyConstruction.count.
Local Notation local_size:=ArithmeticAtomicApplyConstruction.local_size.
Local Notation source_head:=ArithmeticAtomicApplyConstruction.source_head.
Definition application P r n f u:=ArithmeticCheckerFacts.fact (worker_table P) (Succ (worker_bound P))
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;f;u;binary TApp f u].
Definition application_head (P:parameters) r n f u:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [r;n;f;u;binary TApp f u].
Lemma application_rename P r n f u g : rename_formula g (application P r n f u)=
  application (rename_parameters g P) (rename_term g r) (rename_term g n) (rename_term g f) (rename_term g u).
Proof. unfold application;cbn [worker_table worker_bound];rewrite ArithmeticCheckerFacts.fact_rename;cbn [map];rewrite binary_rename;reflexivity. Qed.
Lemma application_head_rename P r n f u g : rename_term g (application_head P r n f u)=
  application_head (rename_parameters g P) (rename_term g r) (rename_term g n) (rename_term g f) (rename_term g u).
Proof. unfold application_head,ArithmeticHereditaryProgram.query;rewrite invoke_rename;cbn [map];rewrite binary_rename;reflexivity. Qed.
Definition constructor G k P r n a b u (HM:derives G (conditions P))
  (HB:derives G (Le (application_head P r n (shape k a b) u) (worker_bound P))) :
  derives G (application P r n (shape k a b) u).
Proof. destruct k;first [eapply ArithmeticHereditaryConstructors.apply_sort|eapply ArithmeticHereditaryConstructors.apply_variable|
  eapply ArithmeticHereditaryConstructors.apply_product|eapply ArithmeticHereditaryConstructors.apply_application];
  first [exact (worker_model G P HM)|exact HB]. Defined.
Definition branch_step G k P r n f u (HM:derives G (conditions P))
  (HB:derives G (Le (application_head P r n f u) (worker_bound P))) :
  branch (source_clause k) G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
    (query AtomicNormal [n;f]) (application P r n f u).
Proof.
  pose proof (push (count k) (normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push (count k) (normal_bound P) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite application_head_rename in PB.
  unfold branch;rewrite local_size;unfold raise;rewrite application_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (source_clause k) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
      (slot AtomicNormal) [Var 0;shape k (Var 1) (Var 2)] [n;f] 1 (source_head k) (here _ _)) as HF end.
  cbn [nth] in HF;rewrite local_size in HF.
  eapply transport;[|eapply (constructor _ k (up_parameters (count k) P));[apply under;exact PM|]].
  - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HF|split;[apply eq_reflexivity|split;[apply binary_equal;[exact HF|apply eq_reflexivity]|exact tt]]]]].
  - eapply left_equality;[apply symmetry,call_equal|apply under;exact PB].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HF|split;[apply eq_reflexivity|split;[apply binary_equal;[exact HF|apply eq_reflexivity]|exact tt]]]]].
Defined.
Definition from_head G P r n f u (HM:derives G (conditions P))
  (HA:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) AtomicNormal [n;f]))
  (HB:derives G (Le (application_head P r n f u) (worker_bound P))) : derives G (application P r n f u).
Proof.
  eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact HA].
  split;[exact (branch_step G ArithmeticAtomicApplyConstruction.SortHead P r n f u HM HB)|].
  split;[exact (branch_step G ArithmeticAtomicApplyConstruction.VariableHead P r n f u HM HB)|].
  split;[exact (branch_step G ArithmeticAtomicApplyConstruction.ProductHead P r n f u HM HB)|].
  split;[exact (branch_step G ArithmeticAtomicApplyConstruction.ApplicationHead P r n f u HM HB)|exact tt].
Defined.

Definition children G P q n a b (M:derives G (conditions P))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal P n (binary (tag q) a b))) :
 derives G (ArithmeticNormalViews.children q (normal_table P) (Succ (normal_bound P)) n a b).
Proof.
 eapply ArithmeticNormalViews.node_children;[exact (normal_model G P M)|].
 destruct q;[eapply ArithmeticNormalAtomicView.normal_atomic|exact N|eapply ArithmeticNormalAtomicView.normal_atomic];
   first [discriminate|exact (normal_model G P M)|exact N].
Defined.
Definition first G P q n a b (M:derives G (conditions P))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal P n (binary (tag q) a b))) :
 derives G (ArithmeticHereditaryNormalSyntax.normal P n a).
Proof.
 pose proof (and_left _ _ _ (children G P q n a b M N)) as H.
 destruct q;[exact H|exact H|eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact (normal_model G P M)|exact H]].
Defined.
Definition second G P q n a b (M:derives G (conditions P))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal P n (binary (tag q) a b))) :
 derives G (ArithmeticHereditaryNormalSyntax.normal P (next q n) b).
Proof. eapply and_right;exact (children G P q n a b M N). Defined.
Definition from_normal G P n f u (M:derives G (conditions P))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal P n (binary TApp f u)))
 (B:derives G (Le (application_head P Zero n f u) (worker_bound P))) : derives G (application P Zero n f u).
Proof. eapply from_head;[exact M|eapply and_left;exact (children G P AppNode n f u M N)|exact B]. Defined.
End ArithmeticFusedZeroHead.
Print Assumptions ArithmeticFusedZeroHead.from_normal.

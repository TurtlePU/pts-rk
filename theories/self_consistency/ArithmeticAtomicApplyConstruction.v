(** Every literal atomic head constructs neutral hereditary application.
    No accepted application or normalization output is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors
  ArithmeticIdentityWorkerBounds ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax.
Module ArithmeticAtomicApplyConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax.
Inductive kind:=SortHead|VariableHead|ProductHead|ApplicationHead.
Definition source_clause k:=match k with SortHead=>normal_sort|VariableHead=>normal_variable|ProductHead=>normal_product|ApplicationHead=>normal_application end.
Definition count k:=match k with SortHead|VariableHead=>2|_=>3 end.
Definition shape k a b:=match k with SortHead=>unary TSort a|VariableHead=>unary TVar a|ProductHead=>binary TPi a b|ApplicationHead=>binary TApp a b end.
Lemma local_size k : local_count (ArithmeticRelativeHornSyntax.body (source_clause k))=count k.
Proof. destruct k;reflexivity. Qed.
Lemma source_head k : ArithmeticHornProofs.head (ArithmeticRelativeHornSyntax.body (source_clause k))=
  query AtomicNormal [Var 0;shape k (Var 1) (Var 2)].
Proof. destruct k;reflexivity. Qed.
Definition application P r n f u:=ArithmeticCheckerFacts.fact (worker_table P) (Succ (worker_bound P))
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;f;u;binary TApp f u].
Definition application_head (P:parameters) r n f u:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [r;n;f;u;binary TApp f u].
Lemma application_rename P r n f u g : rename_formula g (application P r n f u)=
  application (rename_parameters g P) (rename_term g r) (rename_term g n) (rename_term g f) (rename_term g u).
Proof. destruct P;unfold application,rename_parameters,map_parameters;cbn [worker_table worker_bound];rewrite ArithmeticCheckerFacts.fact_rename;cbn [map];rewrite binary_rename;reflexivity. Qed.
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
  (HA:derives G (normal false P n f))
  (HB:derives G (Le (application_head P r n f u) (worker_bound P))) : derives G (application P r n f u).
Proof.
  eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact HA].
  split;[exact (branch_step G SortHead P r n f u HM HB)|].
  split;[exact (branch_step G VariableHead P r n f u HM HB)|].
  split;[exact (branch_step G ProductHead P r n f u HM HB)|].
  split;[exact (branch_step G ApplicationHead P r n f u HM HB)|exact tt].
Defined.
Definition apply_atomic G P r n f u (HM:derives G (conditions P))
  (HA:derives G (normal false P n f))
  (HR:derives G (Le r (syntax_bound P))) (HN:derives G (Le n (syntax_bound P)))
  (HT:derives G (Le (binary TApp f u) (syntax_bound P))) : derives G (application P r n f u).
Proof.
  eapply from_head;[exact HM|exact HA|].
  eapply transitive;[apply ArithmeticIdentityWorkerBounds.five|exact (worker_capacity G P HM)].
  - exact HR.
  - exact HN.
  - eapply transitive;[apply forget_successor,first_bound|exact HT].
  - eapply transitive;[apply forget_successor,second_bound|exact HT].
  - exact HT.
Defined.
End ArithmeticAtomicApplyConstruction.
Print Assumptions ArithmeticAtomicApplyConstruction.apply_atomic.

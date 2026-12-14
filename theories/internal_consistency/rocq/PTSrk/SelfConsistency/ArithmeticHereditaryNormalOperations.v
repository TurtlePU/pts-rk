(** Concrete operations used by the joint normality invariant. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticNormalCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticNormalConstructors ArithmeticNormalAtomicView
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticInvariantLookup ArithmeticNormalPush ArithmeticNormalEnvironmentConstructors ArithmeticNormalEnvironmentBounds
  ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.
Module ArithmeticHereditaryNormalOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Definition root_field G P op xs i (HB:derives G (Le (query op xs) (worker_bound P))) :
  derives G (Le (nth i xs Zero) (worker_bound P)).
Proof. eapply transitive;[exact (call_field G (slot op) xs i)|exact HB]. Defined.
Definition normal_capacity G P n t (HM:derives G (conditions P))
  (HN:derives G (Le n (worker_bound P))) (HT:derives G (Le t (worker_bound P))) :
  derives G (Le (both_head n t) (normal_bound P)).
Proof.
  eapply ArithmeticNormalEnvironmentBounds.normal_head;[exact (capacities G P HM)| |exact HT].
  apply successor_right;eapply transitive;[exact HN|apply extend_right].
Defined.
Definition normal_sort G P n a (HM:derives G (conditions P))
  (HN:derives G (Le n (worker_bound P))) (HT:derives G (Le (unary TSort a) (worker_bound P)))
  (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a])) : derives G (normal P n (unary TSort a)).
Proof.
  pose proof (normal_capacity G P n (unary TSort a) HM HN HT) as HB.
  eapply ArithmeticNormalConstructors.atomic;[exact (normal_model G P HM)| |eapply transitive;[apply (kind_bound G true)|exact HB]].
  eapply (ArithmeticNormalConstructors.leaf G false);[exact (normal_model G P HM)|exact HS|eapply transitive;[apply (kind_bound G false)|exact HB]].
Defined.
Definition normal_node G P q n a b (HM:derives G (conditions P))
  (HN:derives G (Le n (worker_bound P))) (HT:derives G (Le (binary (tag q) a b) (worker_bound P)))
  (HA:derives G (fact (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot (normal_op (ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.first_normal q))) [n;a]))
  (HB:derives G (normal P (next q n) b)) : derives G (normal P n (binary (tag q) a b)).
Proof.
  pose proof (normal_capacity G P n (binary (tag q) a b) HM HN HT) as HC.
  destruct q.
  - eapply ArithmeticNormalConstructors.atomic;[exact (normal_model G P HM)| |eapply transitive;[apply (kind_bound G true)|exact HC]].
    eapply (ArithmeticNormalConstructors.node G PiNode);[exact (normal_model G P HM)|exact HA|exact HB|eapply transitive;[apply (kind_bound G false)|exact HC]].
  - eapply (ArithmeticNormalConstructors.node G LamNode);[exact (normal_model G P HM)|exact HA|exact HB|eapply transitive;[apply (kind_bound G true)|exact HC]].
  - eapply ArithmeticNormalConstructors.atomic;[exact (normal_model G P HM)| |eapply transitive;[apply (kind_bound G true)|exact HC]].
    eapply (ArithmeticNormalConstructors.node G AppNode);[exact (normal_model G P HM)|exact HA|exact HB|eapply transitive;[apply (kind_bound G false)|exact HC]].
Defined.
Definition neutral_apply G P tg n f u (HD:tg<>TLam) (HM:derives G (conditions P))
  (HN:derives G (Le n (worker_bound P))) (HT:derives G (Le (binary TApp (unary tg f) u) (worker_bound P)))
  (HF:derives G (normal P n (unary tg f))) (HU:derives G (normal P n u)) :
  derives G (normal P n (binary TApp (unary tg f) u)).
Proof.
  eapply (normal_node G P AppNode);[exact HM|exact HN|exact HT| |exact HU].
  eapply ArithmeticNormalAtomicView.normal_atomic;[exact HD|exact (normal_model G P HM)|exact HF].
Defined.
Definition lookup_normal G P E n i u (HM:derives G (conditions P)) (HE:derives G (environment P n E))
  (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (normal P n u).
Proof. eapply ArithmeticInvariantLookup.lookup_entry;[exact (worker_model G P HM)|exact (entry_model G P HM)|exact HE|exact HG]. Defined.
Definition lifted_normal G P n E F (HM:derives G (conditions P)) (HN:derives G (Le n (worker_bound P)))
  (HB:derives G (Le (binary GExtend F (unary TVar (nc 0))) (worker_bound P)))
  (HE:derives G (environment P n E))
  (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;F])) :
  derives G (environment P (Succ n) (binary GExtend F (unary TVar (nc 0)))).
Proof.
  eapply ArithmeticNormalEnvironmentConstructors.lifted_normal;[exact (original_model G P HM)|exact (normal_model G P HM)|exact (entry_model G P HM)|
    exact (worker_model G P HM)|exact (capacities G P HM)| |exact HB|exact HE|exact HS].
  eapply transitive;[exact HN|apply extend_right].
Defined.
Definition push_normal G P m n u E (HM:derives G (conditions P)) (HN:derives G (normal P n u))
  (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [m;n;u;E])) : derives G (environment P (Add m n) E).
Proof. eapply ArithmeticNormalPush.push_normal;[exact (original_model G P HM)|exact (normal_model G P HM)|exact (entry_model G P HM)|
  exact (worker_model G P HM)|exact (capacities G P HM)|exact HN|exact HS]. Defined.
End ArithmeticHereditaryNormalOperations.
Print Assumptions ArithmeticHereditaryNormalOperations.normal_node.
Print Assumptions ArithmeticHereditaryNormalOperations.push_normal.

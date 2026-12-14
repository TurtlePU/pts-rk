(** Actual identity-environment lookup and binder lifting, with literal normality views. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram ArithmeticHereditaryIdentitySetup ArithmeticHereditaryIdentitySyntax ArithmeticVariableLookup ArithmeticVariableIdentity ArithmeticVariableEnvironmentShift ArithmeticVariableEnvironmentConstructors ArithmeticVariableEnvironmentBounds ArithmeticNumericConstructors ArithmeticAtomicNormalPromotion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNormalInversion.
Module ArithmeticHereditaryIdentityOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryIdentitySetup.ArithmeticHereditaryIdentitySetup ArithmeticHereditaryIdentitySyntax.ArithmeticHereditaryIdentitySyntax.
Definition variable_lookup G P E i a u (HM:derives G (conditions P)) (HE:derives G (variables P E))
  (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
  (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i])) : derives G (Eq u (unary TVar a)).
Proof.
  eapply (ArithmeticVariableLookup.lookup_entry G (syntax_bound P) (worker_bound P) (entry_bound P)
    (syntax_table P) (entry_table P) (worker_table P) E Zero i a u).
  - exact (original_model G P HM).
  - exact (worker_model G P HM).
  - exact (entry_model G P HM).
  - exact HE.
  - exact HG.
  - eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[apply symmetry,ArithmeticAdditionOrder.left_zero|exact tt]].
Defined.
Definition lifted_variables G P E F (HM:derives G (conditions P)) (HE:derives G (variables P E))
  (HS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;F]))
  (HB:derives G (Le (binary GExtend F (unary TVar (nc 0))) (worker_bound P))) :
  derives G (variables P (binary GExtend F (unary TVar (nc 0)))).
Proof.
  eapply ArithmeticVariableEnvironmentConstructors.extension;[exact (entry_model G P HM)| | |].
  - eapply ArithmeticVariableEnvironmentShift.shift_variables;[exact (original_model G P HM)|exact (entry_model G P HM)|exact (worker_model G P HM)|exact (capacities G P HM)|apply zero|exact HE|exact HS].
  - eapply ArithmeticNumericConstructors.zero;[exact (original_model G P HM)|exact (zero_capacity G P HM)].
  - eapply ArithmeticVariableEnvironmentBounds.head_bound;[exact (capacities G P HM)|apply zero|exact HB].
Defined.
Definition binder_kind (lam:bool):=if lam then LamNode else PiNode.
Definition binder_children G P lam n a b (HM:derives G (conditions P))
  (HN:derives G (normal P n (binary (tag (binder_kind lam)) a b))) :
  derives G (And (normal P n a) (normal P (Succ n) b)).
Proof.
  destruct lam.
  - exact (ArithmeticNormalViews.node_children G LamNode (normal_bound P) (syntax_table P) (Succ (syntax_bound P))
      (normal_table P) (Succ (normal_bound P)) n a b (normal_model G P HM) HN).
  - eapply (ArithmeticNormalViews.node_children G PiNode);[exact (normal_model G P HM)|].
    eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact (normal_model G P HM)|exact HN].
Defined.
Definition application_children G P n f u (HM:derives G (conditions P))
  (HN:derives G (normal P n (binary TApp f u))) : derives G (And (atomic P n f) (normal P n u)).
Proof.
  eapply (ArithmeticNormalViews.node_children G AppNode);[exact (normal_model G P HM)|].
  eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact (normal_model G P HM)|exact HN].
Defined.
Definition atomic_normal G P n t (HM:derives G (conditions P)) (HA:derives G (atomic P n t)) : derives G (normal P n t).
Proof. eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact (normal_model G P HM)|exact HA]. Defined.
Definition no_atomic_lambda G P n a b (HM:derives G (conditions P))
  (HA:derives G (atomic P n (binary TLam a b))) : derives G Bot.
Proof. eapply ArithmeticNormalInversion.atomic_no_lambda;[exact (normal_model G P HM)|exact HA]. Defined.
End ArithmeticHereditaryIdentityOperations.
Print Assumptions ArithmeticHereditaryIdentityOperations.lifted_variables.
Print Assumptions ArithmeticHereditaryIdentityOperations.binder_children.

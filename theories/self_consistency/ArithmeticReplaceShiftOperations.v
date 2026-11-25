(** Reuse actual lookup construction, binder insertion, and worker functionality
    at the fixed capacities of input-shift coherence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticIndexBump
  ArithmeticHereditaryProgram ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionality
  ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentInsertionLookup ArithmeticEnvironmentInsertionLift ArithmeticInsertionLookupSyntax
  ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.
Module ArithmeticReplaceShiftOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticIndexBump.ArithmeticIndexBump ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax.
Definition function_parameters P:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters
  (syntax_bound P) (worker_bound P) (syntax_table P) (worker_table P).
Definition lookup_parameters P:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters
  (syntax_bound P) (lookup_bound P) (syntax_table P) (lookup_table P).
Definition function_conditions G P (HM:derives G (conditions P)) :
  derives G (ArithmeticHereditaryFunctionSetup.conditions (function_parameters P)).
Proof. apply and_intro;[exact (original_model G P HM)|exact (worker_model G P HM)]. Defined.
Definition lookup_conditions G P (HM:derives G (conditions P)) :
  derives G (ArithmeticHereditaryFunctionSetup.conditions (lookup_parameters P)).
Proof. apply and_intro;[exact (original_model G P HM)|exact (lookup_model G P HM)]. Defined.
Definition export G P op xs (HM:derives G (conditions P))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs)) :
  derives G (fact (lookup_table P) (Succ (lookup_bound P)) (slot op) xs).
Proof. exact (ArithmeticEnvironmentInsertionBounds.export G (worker_bound P) (lookup_bound P)
  (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (lookup_table P) op xs
  (worker_model G P HM) (lookup_model G P HM) (lookup_capacity G P HM) HF). Defined.
Definition lookup_bump G P k E F i j u (HM:derives G (conditions P))
  (BK:derives G (Le k (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
  (HI:derives G (inserted P k E F))
  (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
  (HB:derives G (bump k i j)) : derives G (fact (lookup_table P) (Succ (lookup_bound P)) (slot EnvGet) [F;j;u]).
Proof.
  pose proof (ArithmeticEnvironmentInsertionLookup.lookup_transport G (worker_bound P) (syntax_table P) (Succ (syntax_bound P))
    (worker_table P) (insertion_bound P) (insertion_table P) (lookup_bound P) (lookup_table P) k E F i u
    (worker_model G P HM) (lookup_model G P HM) (insertion_model G P HM) (lookup_capacity G P HM) BK BF HI HG) as HP.
  eapply or_elim;[exact HB| |].
  - eapply transport;[|eapply imp_elim;[eapply and_left;apply under;exact HP|eapply and_left;apply here]].
    split;[apply eq_reflexivity|split;[apply symmetry;eapply and_right;apply here|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|eapply imp_elim;[eapply and_right;apply under;exact HP|eapply and_left;apply here]].
    split;[apply eq_reflexivity|split;[apply symmetry;eapply and_right;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition lifted_insertion G P r n k E F X Z b u s v (HM:derives G (conditions P))
  (HI:derives G (inserted P k E F))
  (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
  (HZ:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [F;Z]))
  (HS:derives G (shifted P (Succ k) b s))
  (HR:derives G (replace P r (Succ n) (binary GExtend X (unary TVar (nc 0))) b u))
  (HT:derives G (replace P r (Succ n) (binary GExtend Z (unary TVar (nc 0))) s v)) :
  derives G (inserted P (Succ k) (binary GExtend X (unary TVar (nc 0))) (binary GExtend Z (unary TVar (nc 0)))).
Proof.
  exact (ArithmeticEnvironmentInsertionLift.same_table G (syntax_bound P) (worker_bound P) (syntax_table P) (worker_table P)
    (insertion_bound P) (insertion_table P) k E F X Z (unary TVar (nc 0))
    (original_model G P HM) (worker_model G P HM) (insertion_model G P HM) (insertion_capacity G P HM)
    (shift_field G P (Succ k) b s 0 HM HS)
    (worker_field G P r (Succ n) (binary GExtend X (unary TVar (nc 0))) b u 2 HR)
    (worker_field G P r (Succ n) (binary GExtend Z (unary TVar (nc 0))) s v 2 HT) HI HX HZ).
Defined.
Definition apply_unique G P r n f u v w (HM:derives G (conditions P))
  (HV:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v]))
  (HW:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;w])) : derives G (Eq v w).
Proof. exact (ArithmeticHereditaryFunctionality.apply_unique G (function_parameters P) r n f u v w (function_conditions G P HM) HV HW). Defined.
End ArithmeticReplaceShiftOperations.
Print Assumptions ArithmeticReplaceShiftOperations.lookup_bump.
Print Assumptions ArithmeticReplaceShiftOperations.lifted_insertion.

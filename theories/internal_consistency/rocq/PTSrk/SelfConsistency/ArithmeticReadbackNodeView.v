(** Complete two-child readback comparison. Constructor inversion handles
    atomic product/application; lambda readback additionally rules out the
    atomic and expansion alternatives inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticBinaryConstructors
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion
  ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackNodeAgreement ArithmeticReadbackLambdaCases.
Module ArithmeticReadbackNodeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticReadbackNodeAgreement.ArithmeticReadbackNodeAgreement.
Definition node_value G q V R m T k a b da db A B e v (HM:derives G (model V R m T (Succ V)))
  (HU:derives G (one_at (first_normal q) V T (Succ V) da)) (HV:derives G (one_at true V T (Succ V) db))
  (HA:derives G (fact T (Succ V) (op (first_normal q)) [k;a;da;A]))
  (HB:derives G (fact T (Succ V) ReadN [next q k;b;db;B]))
  (HK:derives G (fact T (Succ V) (op (normal q)) [k;binary (tag q) a b;e;v])) :
  derives G (Eq (binary (tag q) A B) v).
Proof.
  destruct q.
  - eapply run;[|exact (atomic_invert G TPi V R m T (Succ V) k (pair_term a b) e v HM HK)].
    split;[exact (pair_branch G PiNode V R m T k a b da db A B e v HU HV HA HB)|exact tt].
  - eapply cases;[|exact HM|exact HK].
    split;[exact (ArithmeticReadbackLambdaCases.rejects G false V R m T (Succ V) k a b e v _ HM)|].
    split;[exact (pair_branch G LamNode V R m T k a b da db A B e v HU HV HA HB)|].
    split;[exact (ArithmeticReadbackLambdaCases.rejects G true V R m T (Succ V) k a b e v _ HM)|exact tt].
  - eapply run;[|exact (atomic_invert G TApp V R m T (Succ V) k (pair_term a b) e v HM HK)].
    split;[exact (pair_branch G AppNode V R m T k a b da db A B e v HU HV HA HB)|exact tt].
Defined.
End ArithmeticReadbackNodeView.
Print Assumptions ArithmeticReadbackNodeView.node_value.

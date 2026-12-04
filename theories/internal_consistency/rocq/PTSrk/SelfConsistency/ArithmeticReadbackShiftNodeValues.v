(** Binary readback insertion consumes the two original child facts and
    the supplied Shift views, then constructs the original auxiliary clause. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
Module ArithmeticReadbackShiftNodeValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition values_bound G op W n d a b x y (EA:derives G (Eq a x)) (EB:derives G (Eq b y))
  (HB:derives G (Le (query op [n;a;d;b]) W)) : derives G (Le (query op [n;x;d;y]) W).
Proof.
  eapply left_equality;[apply call_equal|exact HB].
  split;[apply eq_reflexivity|split;[exact EA|split;[apply eq_reflexivity|split;[exact EB|exact tt]]]].
Defined.
Definition values_transport G op W T n d a b x y (EA:derives G (Eq a x)) (EB:derives G (Eq b y))
  (HF:derives G (fact T (Succ W) (slot op) [n;x;d;y])) : derives G (fact T (Succ W) (slot op) [n;a;d;b]).
Proof.
  eapply transport;[|exact HF].
  split;[apply eq_reflexivity|split;[apply symmetry;exact EA|split;[apply eq_reflexivity|split;[apply symmetry;exact EB|exact tt]]]].
Defined.
Definition values_complete G q P n k a b da db x y t v aa bb xx yy
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HA:derives G (one_at (read_kind (first_normal q)) P da))
  (HB:derives G (one_at NormalRead P db))
  (F1:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (first_normal q))) [n;a;da;x]))
  (F2:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [next q n;b;db;y]))
  (IP:derives G (ArithmeticShiftNodeView.point q (shift_table P) (Succ (shift_bound P)) k a b t aa bb))
  (OP:derives G (ArithmeticShiftNodeView.point q (shift_table P) (Succ (shift_bound P)) k x y v xx yy))
  (HW:derives G (Le (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [Succ n;t;binary (certificate_tag q) da db;v]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (normal q)))
    [Succ n;t;binary (certificate_tag q) da db;v]).
Proof.
  pose proof (source_shift_bound G P HM) as HC.
  assert (FA:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (first_normal q))) [Succ n;aa;da;xx])).
  { rewrite <-read_operation.
    eapply (use_one _ (read_kind (first_normal q)));[exact HA|exact HC|exact HK|rewrite read_operation;exact F1|
      eapply and_left;eapply and_right;exact IP|eapply and_left;eapply and_right;exact OP]. }
  assert (FB:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadN) [next q (Succ n);bb;db;yy])).
  { rewrite ArithmeticShiftNodeSquare.next_succ.
    eapply (use_one _ NormalRead);[exact HB|exact HC|apply ArithmeticScopeWeakeningSteps.next_monotone;exact HK|exact F2|
      eapply and_right;eapply and_right;exact IP|eapply and_right;eapply and_right;exact OP]. }
  eapply values_transport;[eapply and_left;exact IP|eapply and_left;exact OP|].
  eapply ArithmeticReadbackConstructors.node;[exact (target_auxiliary G P HM)|exact FA|exact FB|].
  exact (values_bound G _ (out_aux_bound P) (Succ n) _ t v _ _ (and_left _ _ _ IP) (and_left _ _ _ OP) HW).
Defined.
End ArithmeticReadbackShiftNodeValues.
Print Assumptions ArithmeticReadbackShiftNodeValues.values_complete.

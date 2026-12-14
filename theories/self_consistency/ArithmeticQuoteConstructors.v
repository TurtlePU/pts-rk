(** Construct identity readback at leaves, wrappers and binary nodes in one
    fixed larger auxiliary model. The original input fact supplies all bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticQuoteSlack ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax.
Module ArithmeticQuoteConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticQuoteEnvelopes.ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax.ArithmeticQuoteOutputSyntax.
Definition head_bound G normal V T Z n t d (HC:derives G (Le (limit V) Z))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t])) (HD:derives G (envelope (exponent normal t) d)) :
  derives G (Le (query (op normal) [n;t;d;t]) Z).
Proof.
  eapply transitive;[|exact HC].
  apply ArithmeticQuoteEnvelopes.head_bound;[| |exact HD];apply reflects;
    first [exact (field_bound G T (Succ V) (slot (normal_op normal)) [n;t] 0 HF)|
      exact (field_bound G T (Succ V) (slot (normal_op normal)) [n;t] 1 HF)].
Defined.
Definition leaf G variable V T Z U R m n a (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z))
  (HN:derives G (fact T (Succ V) AtomicNormal [n;unary (ArithmeticReadbackConstructors.leaf_tag variable) a]))
  (HS:derives G (ArithmeticCheckerFacts.fact R m Scope [n;unary (ArithmeticReadbackConstructors.leaf_tag variable) a])) :
  derives G (certificate false Z U n (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)).
Proof.
  assert (HD:derives G (envelope (exponent false (unary (ArithmeticReadbackConstructors.leaf_tag variable) a))
    (atom (ArithmeticReadbackConstructors.leaf_tag variable)))).
  { apply ArithmeticQuoteSlack.literal;[destruct variable;cbn [ArithmeticReadbackConstructors.leaf_tag ArithmeticTreeCodes.tag_number];lia|
      apply ArithmeticQuoteSlack.base_small]. }
  eapply introduce;[exact HD|].
  eapply ArithmeticReadbackConstructors.leaf;[exact HM|exact HS|].
  exact (head_bound G false V T Z _ _ _ HC HN HD).
Defined.
Definition atomic G V T Z U R m n t (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z)) (HN:derives G (fact T (Succ V) Normal [n;t]))
  (HA:derives G (certificate false Z U n t)) : derives G (certificate true Z U n t).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite fact_rename in PN;cbn [map] in PN.
  eapply ex_elim;[exact HA|].
  unfold shift_formula;rewrite certificate_rename.
  match goal with |-derives ?C _=>assert (HD:derives C (envelope (exponent true (shift_term t)) (unary CVar (Var 0)))) by
    (apply atomic_wrapper;eapply and_left;eapply and_right;apply here) end.
  eapply introduce;[exact HD|].
  eapply ArithmeticReadbackConstructors.atomic;[apply under;exact PM|eapply and_right;eapply and_right;apply here|].
  eapply (head_bound _ true);[apply under;exact PC|apply under;exact PN|exact HD].
Defined.
Definition node G q V T Z U R m n a b da db (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z))
  (HN:derives G (fact T (Succ V) (normal_op (normal q)) [n;binary (tag q) a b]))
  (HA:derives G (envelope (exponent (first_normal q) a) da))
  (HFA:derives G (fact U (Succ Z) (op (first_normal q)) [n;a;da;a]))
  (HB:derives G (envelope (exponent true b) db))
  (HFB:derives G (fact U (Succ Z) ReadN [next q n;b;db;b])) :
  derives G (certificate (normal q) Z U n (binary (tag q) a b)).
Proof.
  pose proof (binary_envelope G q a b da db HA HB) as HD.
  eapply introduce;[exact HD|].
  eapply ArithmeticReadbackConstructors.node;[exact HM|exact HFA|exact HFB|].
  exact (head_bound G (normal q) V T Z _ _ _ HC HN HD).
Defined.
End ArithmeticQuoteConstructors.
Print Assumptions ArithmeticQuoteConstructors.leaf.
Print Assumptions ArithmeticQuoteConstructors.atomic.
Print Assumptions ArithmeticQuoteConstructors.node.

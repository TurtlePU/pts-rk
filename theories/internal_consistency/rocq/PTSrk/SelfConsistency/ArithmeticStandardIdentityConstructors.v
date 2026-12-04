(** Zero-count constructors with capacities derived from actual original
    scope fields. The same two supplied auxiliary tables are used throughout. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticScopeConstructors.
Module ArithmeticStandardIdentityConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors.
Definition query_bound G W T V n t j (HC:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HJ:derives G (Eq j Zero)) (HF:derives G (fact T (Succ W) Scope [n;t])) :
 derives G (Le (ArithmeticStandardProgram.query n t j t) V).
Proof.
 eapply ArithmeticStandardBounds.head_bound;[exact HC| | | |].
 - apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 0 HF).
 - apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 1 HF).
 - eapply left_equality;[apply symmetry;exact HJ|apply zero].
 - apply reflects;exact (field_bound G T (Succ W) Scope [n;t] 1 HF).
Defined.
Definition leaf G W T U R m H V S (variable:bool) n a
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;unary (leaf_tag variable) a])) :
 derives G (ArithmeticStandardProgram.fact V S n (unary (leaf_tag variable) a) Zero (unary (leaf_tag variable) a)).
Proof.
 eapply (ArithmeticStandardConstructors.leaf_intro _ _ _ _ _ variable (if variable then 1 else 0));
 [destruct variable;reflexivity|exact MS| |].
 - eapply ArithmeticHeadPathProgram.identity;[exact MH|eapply query_bound;[exact CH|apply eq_reflexivity|exact HF]].
 - eapply query_bound;[exact CS|apply eq_reflexivity|exact HF].
Defined.
Definition zero_count G : derives G (Eq (Add Zero (Add Zero Zero)) Zero).
Proof. eapply transitivity;apply ArithmeticAdditionOrder.left_zero. Defined.
Definition node G W T U R m H V S q n a b
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;binary (tag q) a b]))
 (HA:derives G (ArithmeticStandardProgram.fact V S n a Zero a))
 (HB:derives G (ArithmeticStandardProgram.fact V S (next q n) b Zero b)) :
 derives G (ArithmeticStandardProgram.fact V S n (binary (tag q) a b) Zero (binary (tag q) a b)).
Proof.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply zero_count|apply eq_reflexivity|].
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact MS|exact HA|exact HB| |].
 - eapply ArithmeticHeadPathProgram.identity;[exact MH|eapply query_bound;[exact CH|apply eq_reflexivity|exact HF]].
 - eapply query_bound;[exact CS|apply zero_count|exact HF].
Defined.
End ArithmeticStandardIdentityConstructors.
Print Assumptions ArithmeticStandardIdentityConstructors.leaf.
Print Assumptions ArithmeticStandardIdentityConstructors.node.

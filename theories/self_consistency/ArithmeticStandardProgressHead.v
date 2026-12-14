(** Remove a genuine first head step while retaining the old Standard children. The rebuilt continuation uses enlarged actual models, the exact decremented count and derived query bounds; all leaf and binary prefix cases are covered. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressBounds ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup ArithmeticHeadPathFront ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardViews ArithmeticNormalStepConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticScopeConstructors.
Module ArithmeticStandardProgressHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressSyntax.ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup.ArithmeticStandardProgressSetup ArithmeticScopeConstructors.ArithmeticScopeConstructors.

Definition weak_field G B N n t d s z (HF:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;s])) : derives G (Le (nth z [n;t;d;s] Zero) B).
Proof. apply reflects;exact (field_bound G N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;s] z HF). Defined.
Definition tail_bound G B j k (HE:derives G (Eq j (Succ k))) (HJ:derives G (Le j B)) : derives G (Le k B).
Proof. apply forget_successor;eapply left_equality;[exact HE|exact HJ]. Defined.
Definition weak_value G B R m N H S K D Q n t j u s d k
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HE:derives G (Eq j (Succ k)))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;s]))
 (HC:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D n s k u)) : derives G (result B D Q n t j u).
Proof.
 pose proof (ArithmeticStandardProgressBounds.original G B n u s (weak_field G B N n t d s 3 HW)) as BO.
 apply or_right;eapply introduce;[exact (field G B S n t j u 0 HF)|exact (field G B S n t j u 2 HF)|exact (field G B S n t j u 3 HF)|].
 unfold step_point;apply and_intro;[exact HE|apply and_intro;[exact BO|apply and_intro;[|exact HC]]].
 eapply ArithmeticNormalStepConstructors.weak;[exact (normal_step G B R m N H S K D Q HM)|exact HW| |].
 - eapply transitive;[exact (weak_field G B N n t d s 2 HW)|apply ArithmeticStandardProgressBounds.source_cover].
 - eapply ArithmeticStandardProgressBounds.step_bound;[exact (field G B S n t j u 0 HF)|exact (field G B S n t j u 1 HF)|exact (field G B S n t j u 3 HF)|exact BO].
Defined.
Definition leaf_point G variable B R m N H S K D Q n t j a s d k
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j (unary (leaf_tag variable) a)))
 (HP:derives G (ArithmeticHeadPathFront.point B H N (Succ B) n t j (unary (leaf_tag variable) a) s d k)) :
 derives G (result B D Q n t j (unary (leaf_tag variable) a)).
Proof.
 pose proof (and_left _ _ _ HP) as HE;pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HH;pose proof (and_right _ _ _ (and_right _ _ _ HP)) as HW.
 eapply weak_value;[exact HM|exact HF|exact HE|exact HW|].
 eapply (ArithmeticStandardConstructors.leaf_intro _ _ _ _ _ variable (if variable then 1 else 0));
 [destruct variable;reflexivity|exact (new_standard G B R m N H S K D Q HM)|exact (head_export G B R m N H S K D Q n s k (unary (leaf_tag variable) a) HM HH)|].
 eapply ArithmeticStandardProgressBounds.standard_bound;[exact (field G B S n t j (unary (leaf_tag variable) a) 0 HF)|exact (field G B S n t j (unary (leaf_tag variable) a) 3 HF)| |].
 - exact (tail_bound G B j k HE (field G B S n t j (unary (leaf_tag variable) a) 2 HF)).
 - apply ArithmeticStandardProgressBounds.original;exact (weak_field G B N n t d s 3 HW).
Defined.
Definition node_point G q B R m N H S K D Q n t e x y a b h i j s d k
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h i j))
 (HP:derives G (ArithmeticHeadPathFront.point B H N (Succ B) n t h (binary (tag q) a b) s d k)) :
 derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (and_left _ _ _ HP) as EH;pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HH;pose proof (and_right _ _ _ (and_right _ _ _ HP)) as HW.
 assert (EC:derives G (Eq e (Succ (Add k (Add i j))))).
 { eapply transitivity;[eapply and_left;exact HV|]. eapply transitivity;[apply addition;[exact EH|apply eq_reflexivity]|apply left_successor]. }
 eapply weak_value;[exact HM|exact HF|exact EC|exact HW|].
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact (new_standard G B R m N H S K D Q HM)| | | |].
 - eapply standard_export;[exact HM|eapply and_left;eapply and_right;exact HV].
 - eapply standard_export;[exact HM|eapply and_left;eapply and_right;eapply and_right;exact HV].
 - exact (head_export G B R m N H S K D Q n s k (binary (tag q) a b) HM HH).
 - eapply ArithmeticStandardProgressBounds.standard_bound;[exact (field G B S n t e (binary (tag q) x y) 0 HF)|exact (field G B S n t e (binary (tag q) x y) 3 HF)| |].
   + exact (tail_bound G B e (Add k (Add i j)) EC (field G B S n t e (binary (tag q) x y) 2 HF)).
   + apply ArithmeticStandardProgressBounds.original;exact (weak_field G B N n t d s 3 HW).
Defined.
Definition leaf_positive G variable B R m N H S K D Q n t j a
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j (unary (leaf_tag variable) a)))
 (HP:derives G (ArithmeticHeadPathFront.positive B H N (Succ B) n t j (unary (leaf_tag variable) a))) :
 derives G (result B D Q n t j (unary (leaf_tag variable) a)).
Proof.
 pose proof (push 3 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename,unary_rename in PF.
 unfold ArithmeticHeadPathFront.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite result_rename,unary_rename.
 eapply (leaf_point _ variable);[apply under;exact PM|apply under;exact PF|].
 match goal with |-derives (?A::?GG) _=>pose proof (here GG A) as HH end.
 unfold up in HH;rewrite unary_rename in HH;unfold up;rewrite unary_rename;exact HH.
Defined.
Definition leaf G variable B R m N H S K D Q n t j a
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j (unary (leaf_tag variable) a)))
 (HH:derives G (ArithmeticHeadPathProgram.fact B H n t j (unary (leaf_tag variable) a))) :
 derives G (result B D Q n t j (unary (leaf_tag variable) a)).
Proof.
 eapply or_elim;[exact (ArithmeticHeadPathFront.front G B H N (Succ B) n t j (unary (leaf_tag variable) a) (old_head G B R m N H S K D Q HM) HH)| |].
 - eapply stopped;[eapply and_right;apply here|eapply and_left;apply here].
 - eapply leaf_positive;[apply under;exact HM|apply under;exact HF|apply here].
Defined.
Definition node_positive G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h i j))
 (HP:derives G (ArithmeticHeadPathFront.positive B H N (Succ B) n t h (binary (tag q) a b))) :
 derives G (result B D Q n t e (binary (tag q) x y)).
Proof.
 pose proof (push 3 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename,binary_rename in PF.
 pose proof (push 3 B G _ HV) as PV;unfold raise in PV;rewrite ArithmeticStandardViews.point_rename in PV.
 unfold ArithmeticHeadPathFront.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite result_rename,binary_rename.
 eapply (node_point _ q);[apply under;exact PM|apply under;exact PF|apply under;exact PV|].
 match goal with |-derives (?A::?GG) _=>pose proof (here GG A) as HH end.
 unfold up in HH;rewrite binary_rename in HH;unfold up;rewrite binary_rename;exact HH.
Defined.

End ArithmeticStandardProgressHead.

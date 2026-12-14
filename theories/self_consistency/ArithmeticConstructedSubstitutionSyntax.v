(** A bounded public substitution result containing the actual six output models, both constructed substitutions, the exact structural node count, and a Standard path charged by j + nodes * replacement_count. Auxiliary model witnesses are hidden. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticModelTelescope ArithmeticStandardSubstitutionBudget ArithmeticStandardProgram ArithmeticTermNodesProgram ArithmeticFiniteSetActions ArithmeticWitnessAssignments.
Module ArithmeticConstructedSubstitutionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticModelTelescope.ArithmeticModelTelescope.
Definition storage B:=Add (ArithmeticFiniteSetActions.capacity (Succ (sub B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (nodes B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (common B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (normal B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (path B))) (Add (ArithmeticFiniteSetActions.capacity (Succ (standard B))) (Add (sub B) (nodes B))))))).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [rename_term];rewrite ?sub_rename,?nodes_rename,?common_rename,?normal_rename,?path_rename,?standard_rename);reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;repeat progress (cbn [subst_term];rewrite ?sub_subst,?nodes_subst,?common_subst,?normal_subst,?path_subst,?standard_subst);reflexivity. Qed.
Definition model_bound_0 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (sub B))) (storage B)).
Proof. unfold storage;apply extend_right. Defined.
Definition model_bound_1 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (nodes B))) (storage B)).
Proof. unfold storage;do 1 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition model_bound_2 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (common B))) (storage B)).
Proof. unfold storage;do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition model_bound_3 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (normal B))) (storage B)).
Proof. unfold storage;do 3 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition model_bound_4 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (path B))) (storage B)).
Proof. unfold storage;do 4 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition model_bound_5 G B : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (standard B))) (storage B)).
Proof. unfold storage;do 5 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition sub_bound G B : derives G (Le (sub B) (storage B)).
Proof. unfold storage;do 6 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply extend_right. Defined.
Definition node_bound G B : derives G (Le (nodes B) (storage B)).
Proof. unfold storage;do 6 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply ArithmeticDigitBounds.extend_left. Defined.
Definition counted B S n a b j z l:=BEx (ArithmeticStandardSubstitutionBudget.charge j z l)
 (ArithmeticStandardProgram.fact (shift_term (standard B)) (shift_term S) (shift_term n) (shift_term a) (Var 0) (shift_term b)).
Lemma counted_bounded B S n a b j z l : bounded (counted B S n a b j z l).
Proof. apply bounded_ex,ArithmeticStandardProgram.fact_bounded. Qed.
Lemma counted_rename B S n a b j z l f : rename_formula f (counted B S n a b j z l)=counted (rename_term f B) (rename_term f S) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f j) (rename_term f z) (rename_term f l).
Proof. unfold counted,BEx;cbn [rename_formula rename_term];rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term lift_rename];rewrite !rename_shift,standard_rename;reflexivity. Qed.
Lemma counted_subst B S n a b j z l f : subst_formula f (counted B S n a b j z l)=counted (subst_term f B) (subst_term f S) (subst_term f n) (subst_term f a) (subst_term f b) (subst_term f j) (subst_term f z) (subst_term f l).
Proof. unfold counted,BEx;cbn [subst_formula subst_term];rewrite ArithmeticStandardProgram.fact_subst;cbn [subst_term lift_subst];rewrite !lift_shift,standard_subst;reflexivity. Qed.
Definition point B n k u v l t j s D T R N H S a b z:=And (certificate (Original (sub B)) D) (And (certificate (Nodes (nodes B)) T) (And (certificate (Original (common B)) R) (And (certificate (Normalized (normal B) R (common B)) N) (And (certificate (Head (path B) N (normal B)) H) (And (certificate (Standard (standard B) H (path B)) S) (And (fact D (Succ (sub B)) Substitute [k;u;t;a]) (And (fact D (Succ (sub B)) Substitute [k;v;s;b]) (And (ArithmeticTermNodesProgram.fact (nodes B) T s z) (counted B S n a b j z l))))))))).
Lemma point_rename B n k u v l t j s D T R N H S a b z f : rename_formula f (point B n k u v l t j s D T R N H S a b z)=point (rename_term f B) (rename_term f n) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f l) (rename_term f t) (rename_term f j) (rename_term f s) (rename_term f D) (rename_term f T) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f a) (rename_term f b) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite !certificate_rename,!fact_rename,ArithmeticTermNodesProgram.fact_rename,counted_rename;cbn [map_request map rename_term];rewrite !sub_rename,!nodes_rename,!common_rename,!normal_rename,!path_rename,!standard_rename;reflexivity. Qed.
Lemma point_subst B n k u v l t j s D T R N H S a b z f : subst_formula f (point B n k u v l t j s D T R N H S a b z)=point (subst_term f B) (subst_term f n) (subst_term f k) (subst_term f u) (subst_term f v) (subst_term f l) (subst_term f t) (subst_term f j) (subst_term f s) (subst_term f D) (subst_term f T) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f a) (subst_term f b) (subst_term f z).
Proof. unfold point;cbn [subst_formula];rewrite !certificate_subst,!fact_subst,ArithmeticTermNodesProgram.fact_subst,counted_subst;cbn [map_request map subst_term];rewrite !sub_subst,!nodes_subst,!common_subst,!normal_subst,!path_subst,!standard_subst;reflexivity. Qed.
Lemma point_bounded B n k u v l t j s D T R N H S a b z : bounded (point B n k u v l t j s D T R N H S a b z).
Proof. unfold point.
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply certificate_bounded|].
apply bounded_and;[apply fact_bounded|].
apply bounded_and;[apply fact_bounded|].
apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
apply counted_bounded. Qed.
Definition package B n k u v l t j s:=exists_block 9 (storage B) (point (up 9 B) (up 9 n) (up 9 k) (up 9 u) (up 9 v) (up 9 l) (up 9 t) (up 9 j) (up 9 s) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename B n k u v l t j s f : rename_formula f (package B n k u v l t j s)=package (rename_term f B) (rename_term f n) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f l) (rename_term f t) (rename_term f j) (rename_term f s).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_subst B n k u v l t j s f : subst_formula f (package B n k u v l t j s)=package (subst_term f B) (subst_term f n) (subst_term f k) (subst_term f u) (subst_term f v) (subst_term f l) (subst_term f t) (subst_term f j) (subst_term f s).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_bounded B n k u v l t j s : bounded (package B n k u v l t j s).
Proof. apply exists_bounded,point_bounded. Qed.
Definition introduce G B n k u v l t j s D T R N H S a b z
 (BD:derives G (Le D (ArithmeticFiniteSetActions.capacity (Succ (sub B)))) )
 (BT:derives G (Le T (ArithmeticFiniteSetActions.capacity (Succ (nodes B)))) )
 (BR:derives G (Le R (ArithmeticFiniteSetActions.capacity (Succ (common B)))) )
 (BN:derives G (Le N (ArithmeticFiniteSetActions.capacity (Succ (normal B)))) )
 (BH:derives G (Le H (ArithmeticFiniteSetActions.capacity (Succ (path B)))) )
 (BS:derives G (Le S (ArithmeticFiniteSetActions.capacity (Succ (standard B)))) )
 (Ba:derives G (Le a (sub B))) (Bb:derives G (Le b (sub B))) (Bz:derives G (Le z (nodes B)))
 (HP:derives G (point B n k u v l t j s D T R N H S a b z)) : derives G (package B n k u v l t j s).
Proof. unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 9 _ _ (fun i=>match i with 8=>D|7=>T|6=>R|5=>N|4=>H|3=>S|2=>a|1=>b|0=>z|_=>Zero end)).
 - intros i Hi. destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];try lia;cbn.
   + eapply transitive;[exact Bz|apply node_bound].
   + eapply transitive;[exact Bb|apply sub_bound].
   + eapply transitive;[exact Ba|apply sub_bound].
   + eapply transitive;[exact BS|apply model_bound_5].
   + eapply transitive;[exact BH|apply model_bound_4].
   + eapply transitive;[exact BN|apply model_bound_3].
   + eapply transitive;[exact BR|apply model_bound_2].
   + eapply transitive;[exact BT|apply model_bound_1].
   + eapply transitive;[exact BD|apply model_bound_0].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.

End ArithmeticConstructedSubstitutionSyntax.

(** One shared interface for either child of all three annotated binary constructors. The recursive premise concerns only the changed child; the conclusion keeps the exact parent structural charge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds ArithmeticStandardViews ArithmeticStandardBoundedPrefix ArithmeticStandardExtensionBudget.
Module ArithmeticStandardCongruenceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds.
Definition output q (side:bool) c d x:=binary (tag q) (if side then x else c) (if side then d else x).
Definition child_context q (side:bool) n:=if side then n else next q n.
Definition child (side:bool) (a b:term):=if side then a else b.
Definition child_count (side:bool) (i j:term):=if side then i else j.
Definition count (side:bool) h i j r:=Add h (if side then Add r j else Add i r).
Lemma output_rename q side c d x r : rename_term r (output q side c d x)=output q side (rename_term r c) (rename_term r d) (rename_term r x).
Proof. destruct side,q;reflexivity. Qed.
Lemma child_context_rename q side n r : rename_term r (child_context q side n)=child_context q side (rename_term r n).
Proof. destruct side,q;reflexivity. Qed.
Lemma child_rename side a b r : rename_term r (child side a b)=child side (rename_term r a) (rename_term r b).
Proof. destruct side;reflexivity. Qed.
Lemma child_count_rename side i j r : rename_term r (child_count side i j)=child_count side (rename_term r i) (rename_term r j).
Proof. destruct side;reflexivity. Qed.
Lemma output_subst q side c d x r : subst_term r (output q side c d x)=output q side (subst_term r c) (subst_term r d) (subst_term r x).
Proof. destruct side,q;reflexivity. Qed.
Lemma child_context_subst q side n r : subst_term r (child_context q side n)=child_context q side (subst_term r n).
Proof. destruct side,q;reflexivity. Qed.
Lemma child_subst side a b r : subst_term r (child side a b)=child side (subst_term r a) (subst_term r b).
Proof. destruct side;reflexivity. Qed.
Lemma child_count_subst side i j r : subst_term r (child_count side i j)=child_count side (subst_term r i) (subst_term r j).
Proof. destruct side;reflexivity. Qed.
Definition inputs q side B H S n t e c d a b h i j p z x:=And (ArithmeticStandardViews.point q B S B H n t e c d a b h i j) (And (Le (Succ Zero) p) (And (Le z p) (And (Le p (ArithmeticCountedModelBounds.nodes B)) (And (Le e B) (Le (output q side c d x) B))))).
Lemma inputs_rename q side B H S n t e c d a b h i j p z x r : rename_formula r (inputs q side B H S n t e c d a b h i j p z x)=inputs q side (rename_term r B) (rename_term r H) (rename_term r S) (rename_term r n) (rename_term r t) (rename_term r e) (rename_term r c) (rename_term r d) (rename_term r a) (rename_term r b) (rename_term r h) (rename_term r i) (rename_term r j) (rename_term r p) (rename_term r z) (rename_term r x).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticStandardViews.point_rename;cbn [rename_term];rewrite output_rename,ArithmeticCountedModelBounds.nodes_rename;reflexivity. Qed.
Lemma inputs_subst q side B H S n t e c d a b h i j p z x r : subst_formula r (inputs q side B H S n t e c d a b h i j p z x)=inputs q side (subst_term r B) (subst_term r H) (subst_term r S) (subst_term r n) (subst_term r t) (subst_term r e) (subst_term r c) (subst_term r d) (subst_term r a) (subst_term r b) (subst_term r h) (subst_term r i) (subst_term r j) (subst_term r p) (subst_term r z) (subst_term r x).
Proof. unfold inputs;cbn [subst_formula];rewrite ArithmeticStandardViews.point_subst;cbn [subst_term];rewrite output_subst,ArithmeticCountedModelBounds.nodes_subst;reflexivity. Qed.
Lemma inputs_bounded q side B H S n t e c d a b h i j p z x : bounded (inputs q side B H S n t e c d a b h i j p z x).
Proof. unfold inputs;apply bounded_and;[apply ArithmeticStandardViews.point_bounded|];repeat apply bounded_and;constructor. Qed.
Definition view G q side B H S n t e c d a b h i j p z x (HI:derives G (inputs q side B H S n t e c d a b h i j p z x)) : derives G (ArithmeticStandardViews.point q B S B H n t e c d a b h i j).
Proof. eapply and_left;exact HI. Defined.
Definition parent_positive G q side B H S n t e c d a b h i j p z x (HI:derives G (inputs q side B H S n t e c d a b h i j p z x)) : derives G (Le (Succ Zero) p).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition child_bound G q side B H S n t e c d a b h i j p z x (HI:derives G (inputs q side B H S n t e c d a b h i j p z x)) : derives G (Le z p).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HI. Defined.
Definition parent_bound G q side B H S n t e c d a b h i j p z x (HI:derives G (inputs q side B H S n t e c d a b h i j p z x)) : derives G (Le p (ArithmeticCountedModelBounds.nodes B)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition count_bound G q side B H S n t e c d a b h i j p z x (HI:derives G (inputs q side B H S n t e c d a b h i j p z x)) : derives G (Le e B).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition output_bound G q side B H S n t e c d a b h i j p z x (HI:derives G (inputs q side B H S n t e c d a b h i j p z x)) : derives G (Le (output q side c d x) B).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition result q side B g n t e c d p x:=ArithmeticStandardBoundedPrefix.result (final_standard B) (g 6) n t (output q side c d x) (ArithmeticStandardExtensionBudget.one_step p e).
Definition recursive q side B g n a b i j z x:=ArithmeticStandardBoundedPrefix.result (final_standard B) (g 6) (child_context q side n) (child side a b) x (ArithmeticStandardExtensionBudget.one_step z (child_count side i j)).
Lemma result_bounded q side B g n t e c d p x : bounded (result q side B g n t e c d p x).
Proof. apply ArithmeticStandardBoundedPrefix.result_bounded. Qed.
Lemma result_rename q side B g n t e c d p x r : rename_formula r (result q side B g n t e c d p x)=result q side (rename_term r B) (fun k=>rename_term r (g k)) (rename_term r n) (rename_term r t) (rename_term r e) (rename_term r c) (rename_term r d) (rename_term r p) (rename_term r x).
Proof. unfold result;rewrite ArithmeticStandardBoundedPrefix.result_rename,final_standard_rename,ArithmeticStandardExtensionBudget.one_step_rename;rewrite ?output_rename,?child_context_rename,?child_rename,?child_count_rename;reflexivity. Qed.
Lemma result_subst q side B g n t e c d p x r : subst_formula r (result q side B g n t e c d p x)=result q side (subst_term r B) (fun k=>subst_term r (g k)) (subst_term r n) (subst_term r t) (subst_term r e) (subst_term r c) (subst_term r d) (subst_term r p) (subst_term r x).
Proof. unfold result;rewrite ArithmeticStandardBoundedPrefix.result_subst,final_standard_subst,ArithmeticStandardExtensionBudget.one_step_subst;rewrite ?output_subst,?child_context_subst,?child_subst,?child_count_subst;reflexivity. Qed.
Lemma recursive_bounded q side B g n a b i j z x : bounded (recursive q side B g n a b i j z x).
Proof. apply ArithmeticStandardBoundedPrefix.result_bounded. Qed.
Lemma recursive_rename q side B g n a b i j z x r : rename_formula r (recursive q side B g n a b i j z x)=recursive q side (rename_term r B) (fun k=>rename_term r (g k)) (rename_term r n) (rename_term r a) (rename_term r b) (rename_term r i) (rename_term r j) (rename_term r z) (rename_term r x).
Proof. unfold recursive;rewrite ArithmeticStandardBoundedPrefix.result_rename,final_standard_rename,ArithmeticStandardExtensionBudget.one_step_rename;rewrite ?output_rename,?child_context_rename,?child_rename,?child_count_rename;reflexivity. Qed.
Lemma recursive_subst q side B g n a b i j z x r : subst_formula r (recursive q side B g n a b i j z x)=recursive q side (subst_term r B) (fun k=>subst_term r (g k)) (subst_term r n) (subst_term r a) (subst_term r b) (subst_term r i) (subst_term r j) (subst_term r z) (subst_term r x).
Proof. unfold recursive;rewrite ArithmeticStandardBoundedPrefix.result_subst,final_standard_subst,ArithmeticStandardExtensionBudget.one_step_subst;rewrite ?output_subst,?child_context_subst,?child_subst,?child_count_subst;reflexivity. Qed.

End ArithmeticStandardCongruenceSyntax.

(** A copied function at a variable head inherits both components of its
    declared product. The variable typing and the lookup may come from
    independent finite models. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypingLeafValues ArithmeticRankStampVariableGrade ArithmeticRankStampRequest ArithmeticGreedyClassifierGrades ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticRankedLookupInterfaces.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation name:=(unary TVar).
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation fp:=ArithmeticGreedyClassifierGrades.footprint.
Definition grades P n D A B a i b j:=And (sorted P n D A a i) (sorted P (Succ n) (Ext D A) B b j).
Lemma grades_ren P n D A B a i b j f:rename_formula f (grades P n D A B a i b j)=grades (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f B) (rename_term f a) (rename_term f i) (rename_term f b) (rename_term f j).
Proof. unfold grades;cbn [rename_formula];rewrite !sorted_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition copy G P Q n D A B a i b j (I:derives G (inc P Q)) (H:derives G (grades P n D A B a i b j)):
 derives G (grades Q n D A B a i b j).
Proof. apply and_intro;eapply ArithmeticGreedyClassifierGrades.lift_sort;first [exact I|eapply and_left;exact H|eapply and_right;exact H]. Defined.
Definition compare G P n D A B C E a i b j c u e v (M:derives G (conditions P))
 (L:derives G (grades P n D A B a i b j)) (R:derives G (grades P n D C E c u e v))
 (H:derives G (Eq (Pi A B) (Pi C E))):derives G (And (Eq i u) (Eq j v)).
Proof.
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ H) as dom;pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ H) as cod.
 apply and_intro;[eapply (sorted_unique _ P n D C)|eapply (sorted_unique _ P (Succ n) (Ext D C) E)];first [exact M|eapply and_left;exact R|eapply and_right;exact R|eapply ArithmeticRankStampRequest.transport;[apply eq_reflexivity|exact dom|eapply and_left;exact L]|eapply ArithmeticRankStampRequest.transport;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact dom]|exact cod|eapply and_right;exact L]].
Defined.
Definition meet G P n D t i A B C E a x b y c u e v (M:derives G (conditions P))
 (F:derives G (typing P n D (name t) (Pi A B))) (N:derives G (number P t i)) (L:derives G (lookup P D i (Pi C E)))
 (G0:derives G (grades P n D A B a x b y)) (G1:derives G (grades P n D C E c u e v)):
 derives G (And (Eq x u) (Eq y v)).
Proof. eapply compare;[exact M|exact G0|exact G1|apply symmetry;eapply ArithmeticTypingLeafValues.variable_value;[exact (original_model _ _ M)|exact (normal_model _ _ M)|exact N|exact L|exact F]]. Defined.
Theorem recover G P Q n D t i A B C E a x b y c u e v (M:derives G (models P)) (N:derives G (models Q))
 (F:derives G (typing P n D (name t) (Pi A B))) (I:derives G (number P t i)) (L:derives G (lookup Q D i (Pi C E)))
 (G0:derives G (grades P n D A B a x b y)) (G1:derives G (grades Q n D C E c u e v)):
 derives G (And (Eq x u) (Eq y v)).
Proof.
 pose (w:=Add (fp P) (fp Q));eapply (ArithmeticSourceModelWitnesses.with_model G w);intros K f R T U H m _ _ _ _ big.
 pose proof (m _ M) as mm;rewrite ArithmeticTypedSourceTransfer.models_rename in mm.
 pose proof (m _ N) as nn;rewrite ArithmeticTypedSourceTransfer.models_rename in nn.
 pose proof (ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ mm big (ArithmeticAdditionCancellation.extend_right K _ _)) as il.
 pose proof (ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ nn big (ArithmeticDigitBounds.extend_left K _ _)) as ir.
 pose proof (m _ G0) as gg;rewrite grades_ren in gg;pose proof (m _ G1) as hh;rewrite grades_ren in hh.
 pose proof (m _ F) as ff;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in ff.
 pose proof (m _ I) as ii;rewrite number_rename in ii;pose proof (m _ L) as ll;unfold lookup in ll;rewrite ArithmeticCheckerFacts.fact_rename in ll;cbn [map] in ll;rewrite ArithmeticBinaryConstructors.binary_rename in ll.
 cbn [rename_formula];eapply meet;[exact big|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ il ff)|exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ il ii)|exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ ir ll)|exact (copy _ _ _ _ _ _ _ _ _ _ _ il gg)|exact (copy _ _ _ _ _ _ _ _ _ _ _ ir hh)].
Qed.
End ArithmeticRankedLookupInterfaces.
Print Assumptions ArithmeticRankedLookupInterfaces.recover.

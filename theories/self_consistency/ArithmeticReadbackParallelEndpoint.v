From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion StructuralCodes ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticUniversalBlocks ArithmeticReadbackParallelInduction ArithmeticReadbackParallelAtomic ArithmeticReadbackParallelExpansion ArithmeticReadbackParallelCases ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticNormalizedFacts.
Module ArithmeticReadbackParallelEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackParallelInduction.ArithmeticReadbackParallelInduction ArithmeticReadbackParallelExpansion.ArithmeticReadbackParallelExpansion ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition expanded G p n t d u (F:settings G p) (N:derives G (viewed p)) (I:derives G (before (property p) d)):ArithmeticReadbackParallelCases.case_for G p n t d u read_expand true.
Proof.
 unfold ArithmeticReadbackParallelCases.case_for,branch,raise;rewrite row_rename.
 match goal with |-derives (?A::?C) _=>
 pose proof (ArithmeticFusedZeroFrameWitnesses.raised 6 (p 0) G A) as m;
 pose proof (lift _ _ _ _ m F) as ff;pose proof (m _ N) as nn;rewrite viewed_rename in nn;pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii;
 let args:=constr:([Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]) in
 pose proof (argument (A::C) read_expand (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot ReadN) args [n;t;d;u] 0 eq_refl (here _ _)) as E0;
 pose proof (argument (A::C) read_expand (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot ReadN) args [n;t;d;u] 1 eq_refl (here _ _)) as E1;
 pose proof (argument (A::C) read_expand (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot ReadN) args [n;t;d;u] 2 eq_refl (here _ _)) as E2;
 pose proof (argument (A::C) read_expand (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (slot ReadN) args [n;t;d;u] 3 eq_refl (here _ _)) as E3;
 pose proof (recursive_premise (A::C) read_expand (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (query ReadN [n;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as W;
 pose proof (recursive_premise (A::C) read_expand (p 3) (Succ(p 2)) (p 1) (Succ(p 0)) (query ReadN [n;t;d;u]) 1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as C0 end.
 eapply ArithmeticReadbackParallelAtomic.retarget;[exact E0|exact E1|exact E3|].
 eapply (expand _ _ (Var 0) (Var 1) (Var 2) (Var 5) (Var 3) (Var 4) ff nn W C0);eapply (child _ _ _ _ _ _ _ _ ii);[eapply right_equality;[exact E2|apply ArithmeticBinaryConstructors.second_bound]|exact C0].
Defined.
Definition step G p b n t d u (F:settings G p) (N:derives G (viewed p)) (I:derives G (before (property p) d)) (R:derives G (read p b n t d u)):derives G (row p b n t u).
Proof.
 destruct b;eapply ArithmeticNormalizedFacts.cases;[|exact (observer _ _ F)|exact R| |exact (observer _ _ F)|exact R].
 - split;[eapply ArithmeticReadbackParallelCases.atomic;eassumption|split;[exact (ArithmeticReadbackParallelCases.node G p n t d u F N I ArithmeticBinaryConstructors.LamNode)|split;[exact (expanded _ _ _ _ _ _ F N I)|exact tt]]].
 - split;[eapply ArithmeticReadbackParallelCases.sort;eassumption|split;[eapply ArithmeticReadbackParallelCases.variable;eassumption|split;[exact (ArithmeticReadbackParallelCases.node G p n t d u F N I ArithmeticBinaryConstructors.PiNode)|split;[exact (ArithmeticReadbackParallelCases.node G p n t d u F N I ArithmeticBinaryConstructors.AppNode)|exact tt]]]].
Defined.
Definition certificate G p b d (F:settings G p) (N:derives G (viewed p)) (I:derives G (before (property p) d)):derives G (one p b d).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 3 (p 0) G A) as m end.
 eapply (step _ (ren (fun j=>3+j) p) b (Var 2) (Var 1) (up 3 d) (Var 0));[exact (lift _ _ _ _ m F)|pose proof (m _ N) as nn;rewrite viewed_rename in nn;exact nn|pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii;exact ii|apply here].
Defined.
Definition all G p (F:settings G p) (N:derives G (viewed p)):derives G (All (property p)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply joint_bounded|]. apply all_intro,imp_intro.
 match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) S) by (intros X H;apply under,renaming;exact H);
  assert (I:derives (A::C) (before (property (ren S p)) (Var 0))) by
  (assert (J:past (property p)=before (property (ren S p)) (Var 0)) by (unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity);exact (eq_rect _ (fun B=>derives (A::C) B) (here _ _) _ J)) end.
 pose proof (m _ N) as nn;rewrite viewed_rename in nn;apply and_intro;eapply certificate;[exact (lift _ _ _ _ m F)|exact nn|exact I|exact (lift _ _ _ _ m F)|exact nn|exact I].
Defined.
Theorem readback G p b n t d u (F:settings G p) (N:derives G (viewed p)) (R:derives G (read p b n t d u)):derives G (row p b n t u).
Proof. pose proof (all_elim _ _ d (all _ _ F N)) as ih;rewrite property_inst in ih;exact (apply_one _ _ _ _ _ _ _ (select _ _ b _ ih) R). Qed.
Theorem endpoint G p b n t d u y L (F:settings G p) (N:derives G (viewed p)) (R:derives G (read p b n t d u)) (T:derives G (history p n t y L)) (Y:derives G (fixed p n y)):derives G (Eq y u).
Proof. exact (imp_elim _ _ _ (and_left _ _ _ (use _ _ _ _ _ _ _ _ (readback G p b n t d u F N R) T)) Y). Qed.
Theorem atomic_heads G p n t d u y L (F:settings G p) (N:derives G (viewed p)) (R:derives G (read p false n t d u)) (T:derives G (history p n t y L)):derives G (heads p L).
Proof. exact (and_right _ _ _ (use _ _ _ _ _ _ _ _ (readback G p false n t d u F N R) T)). Qed.
End ArithmeticReadbackParallelEndpoint.
Print Assumptions ArithmeticReadbackParallelEndpoint.endpoint.
Print Assumptions ArithmeticReadbackParallelEndpoint.atomic_heads.

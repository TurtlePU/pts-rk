(** A zero redex-rank cap gives literal normality in an independently
    supplied normalized checker. Its carrier depends on the visible fields
    of the graded observations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedRedexZeroSyntax ArithmeticRankedRedexZeroCases.
Module ArithmeticRankedRedexZero.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexZeroSyntax.ArithmeticRankedRedexZeroSyntax ArithmeticRankedRedexZeroCases.ArithmeticRankedRedexZeroCases.
Definition cap G p d n t l g h (D:derives G (Eq d Zero)) (E:derives G (entry p d n t l g h)):derives G (entry p Zero n t l g h).
Proof. eapply ArithmeticFactTransport.transport;[|exact E];split;[exact D|repeat split;first [apply eq_reflexivity|exact tt]]. Defined.
Definition mapped G p k s t (I:derives G (before (property p) t)) (D:derives G (Eq (s 0) Zero)) (E:derives G (Eq (source k s) t)) (F:data G k p s):branches G p k s.
Proof. destruct k as [v|lam|redex];[exact tt| |];destruct F as [L R];split.
 all: eapply child;[exact I|eapply right_equality;[exact E|first [apply first_bound|apply second_bound]]|eapply cap;[exact D|first [exact L|exact R]]].
Defined.
Definition step G p t n l g h (M:derives G (models p)) (I:derives G (before (property p) t)) (O:derives G (entry p Zero n t l g h)):derives G (result p n t h).
Proof.
 pose proof (reflects G n (p 0) (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [Zero;n;t;l;g;h] 1 O)) as cn.
 pose proof (reflects G t (p 0) (ArithmeticCheckerFacts.field_bound G (p 1) (Succ (p 0)) Context [Zero;n;t;l;g;h] 2 O)) as ct.
 eapply (ArithmeticRankedRedexCases.invert G p Zero n t l g h);[eapply and_left;exact M|exact O|].
 intros K f mv k s bs ed en et el eg eh tests obs;rewrite result_rename.
 pose proof (mv _ M) as mm;rewrite models_rename in mm;pose proof (mv _ I) as ii;rewrite before_rename,property_rename in ii.
 eapply change_result;[exact en|exact et|exact eh|].
 eapply assemble;[exact mm|eapply left_equality;[apply symmetry;exact en|exact (mv _ cn)]|eapply left_equality;[apply symmetry;exact et|exact (mv _ ct)]|exact ed|exact tests|exact obs|exact (mapped K (ren f p) k s (rename_term f t) ii ed et obs)].
Defined.
Definition at_step G p t (M:derives G (models p)) (I:derives G (before (property p) t)):derives G (at_code p t).
Proof. pose proof (push 4 (p 0) G _ M) as m;unfold raise in m;rewrite models_rename in m.
 pose proof (push 4 (p 0) G _ I) as i;unfold raise in i;rewrite before_rename,property_rename in i.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply step;[apply under;exact m|apply under;exact i|apply here]. Defined.
Theorem project G p n t l g h (M:derives G (models p)) (O:derives G (entry p Zero n t l g h)):derives G (result p n t h).
Proof.
 assert (all:derives G (All (property p))).
 { apply course_of_values;[apply alls_bounded;unfold point,result;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]|].
   apply all_intro,imp_intro;eapply at_step;[pose proof (renaming _ _ Datatypes.S M) as mm;rewrite models_rename in mm;apply under;exact mm|unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;apply here]. }
 pose proof (all_elim G _ t all) as rr;rewrite property_inst in rr;exact (use G p t n l g h rr O).
Qed.
Theorem normal G p n t l g h (M:derives G (models p)) (O:derives G (entry p Zero n t l g h)):
 derives G (ArithmeticNormalizedFacts.fact (p 7) (Succ (p 6)) ArithmeticNormalizedProgram.Normal [n;t]).
Proof. exact (and_left _ _ _ (project G p n t l g h M O)). Qed.
End ArithmeticRankedRedexZero.
Print Assumptions ArithmeticRankedRedexZero.normal.

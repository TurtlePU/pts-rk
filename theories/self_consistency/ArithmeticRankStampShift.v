(** Every genuine original de Bruijn shift preserves the exact stamp of a
    source term, including beneath arbitrary binders and at redex heads. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftInstall ArithmeticRankStampShiftFrame ArithmeticRankStampShiftNodes.
Module ArithmeticRankStampShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampShiftSyntax.ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftFrame.ArithmeticRankStampShiftFrame ArithmeticRankStampShiftNodes.ArithmeticRankStampShiftNodes.
Definition literal G p k s t j u (F:state G p k s t) (S0:derives G (moved p j (source k s) u)) (C:derives G (scoped p (Succ (s 1)) u)):derives G (out p k s u).
Proof. destruct k as [[]|b|b];[eapply var_case|eapply sort_case|eapply (node_case G p true b)|eapply (node_case G p false b)];eassumption. Defined.
Definition step G p d n t l g h j u (M:setup G p) (I:derives G (before (property p) t)) (O:derives G (entry (side p false) d n t l g h)) (S0:derives G (moved p j t u)) (C:derives G (scoped p (Succ n) u)):
 derives G (entry (side p true) d (Succ n) u l g h).
Proof.
 eapply (ArithmeticRankedRedexCases.invert G (side p false) d n t l g h);[exact (fst(fst(fst M)))|exact O|].
 intros K f m k s bl ed en et el eg eh cc data0;unfold entry;rewrite fact_rename.
 set (p':=ren f p);set (t':=rename_term f t);set (u':=rename_term f u).
 assert (F:state K p' k s t').
 { constructor.
   - exact (ArithmeticRankStampShiftInstall.lift G p K f m M).
   - exact bl.
   - exact cc.
   - destruct k as [[]|[]|[]];exact data0.
   - eapply ArithmeticFactTransport.transport;[|pose proof (m _ O) as o;unfold entry in o;rewrite fact_rename in o;exact o].
     repeat split;first [apply symmetry;assumption|exact tt].
   - exact et.
   - pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii;exact ii. }
 assert (s0:derives K (moved p' (rename_term f j) (source k s) u')).
 { eapply ArithmeticFactTransport.transport;[|pose proof (m _ S0) as a;unfold moved in a;rewrite ArithmeticCheckerFacts.fact_rename in a;exact a].
   split;[apply eq_reflexivity|split;[apply symmetry;exact et|split;[apply eq_reflexivity|exact tt]]]. }
 assert (c:derives K (scoped p' (Succ (s 1)) u')).
 { eapply ArithmeticFactTransport.transport;[|pose proof (m _ C) as a;unfold scoped in a;rewrite ArithmeticCheckerFacts.fact_rename in a;exact a].
   split;[apply successor,symmetry;exact en|split;[apply eq_reflexivity|exact tt]]. }
 eapply ArithmeticFactTransport.transport;[|exact (literal K p' k s t' _ u' F s0 c)];split;[exact ed|split;[apply successor;exact en|split;[apply eq_reflexivity|split;[exact el|split;[exact eg|split;[exact eh|exact tt]]]]]].
Defined.
Definition at_step G p t (M:setup G p) (I:derives G (before (property p) t)):derives G (at_code p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 match goal with |-derives ?K _=>set (f:=fun i=>7+i);assert (m:ArithmeticSourceModelWitnesses.extends G K f) by (intros A a;do 3 apply under;apply push;exact a) end.
 eapply (step _ (ren f p) _ _ (rename_term f t));[exact (ArithmeticRankStampShiftInstall.lift G p _ f m M)|pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii;exact ii|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Theorem shift G p d n t l g h j u (M:setup G p) (O:derives G (entry (side p false) d n t l g h))
 (S0:derives G (moved p j t u)) (C:derives G (scoped p (Succ n) u)):derives G (entry (side p true) d (Succ n) u l g h).
Proof.
 assert (a:derives G (All (property p))).
 { apply course_of_values;[apply alls_bounded;unfold point,moved,scoped;repeat first [apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded]|].
   apply all_intro,imp_intro;eapply at_step;[eapply (ArithmeticRankStampShiftInstall.lift G p);[apply ArithmeticSourceModelWitnesses.under_binder|exact M]|unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;apply here]. }
 pose proof (all_elim G _ t a) as z;rewrite property_inst in z;exact (use G p t d n l g h j u z O S0 C).
Qed.
End ArithmeticRankStampShift.
Print Assumptions ArithmeticRankStampShift.shift.

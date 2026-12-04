(** Actual graph and iterated-environment predicates for substitution interchange; the selected entry retains its original numeral certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawReplacementProgram ArithmeticHereditaryProgram ArithmeticRawReplacementTotalSyntax ArithmeticHereditaryNaturalitySetup.
Module ArithmeticRawInterchangeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Definition input P op xs:=ArithmeticCheckerFacts.fact (input_table P) (Succ (input_bound P)) op xs.
Lemma input_rename P op xs rho : rename_formula rho (input P op xs)=input (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold input;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma input_subst P op xs rho : subst_formula rho (input P op xs)=input (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold input;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma input_bounded P op xs : bounded (input P op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition target P op xs:=ArithmeticCheckerFacts.fact (completion_table P) (Succ (completion_bound P)) op xs.
Lemma target_rename P op xs rho : rename_formula rho (target P op xs)=target (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold target;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma target_subst P op xs rho : subst_formula rho (target P op xs)=target (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold target;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma target_bounded P op xs : bounded (target P op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition syntax P op xs:=ArithmeticCheckerFacts.fact (syntax_table P) (Succ (bound P)) op xs.
Lemma syntax_rename P op xs rho : rename_formula rho (syntax P op xs)=syntax (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold syntax;rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma syntax_subst P op xs rho : subst_formula rho (syntax P op xs)=syntax (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold syntax;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term];rewrite bound_subst;reflexivity. Qed.
Lemma syntax_bounded P op xs : bounded (syntax P op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition raw P op xs:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) op xs.
Lemma raw_rename P op xs rho : rename_formula rho (raw P op xs)=raw (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma raw_subst P op xs rho : subst_formula rho (raw P op xs)=raw (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold raw;rewrite ArithmeticRawReplacementProgram.fact_subst;cbn [subst_term];rewrite bound_subst;reflexivity. Qed.
Lemma raw_bounded P op xs : bounded (raw P op xs).
Proof. apply ArithmeticRawReplacementProgram.fact_bounded. Qed.
Definition old P op xs:=ArithmeticCheckerFacts.fact (worker_table P) (Succ (bound P)) (ArithmeticHereditaryProgram.slot op) xs.
Lemma old_rename P op xs rho : rename_formula rho (old P op xs)=old (rename_parameters rho P) op (map (rename_term rho) xs).
Proof. unfold old;rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma old_subst P op xs rho : subst_formula rho (old P op xs)=old (subst_parameters rho P) op (map (subst_term rho) xs).
Proof. unfold old;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term];rewrite bound_subst;reflexivity. Qed.
Lemma old_bounded P op xs : bounded (old P op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition source P m u:=ArithmeticRawReplacementTotalSyntax.source (total P) m u.
Lemma source_rename P m u rho : rename_formula rho (source P m u)=source (rename_parameters rho P) (rename_term rho m) (rename_term rho u).
Proof. unfold source;rewrite ArithmeticRawReplacementTotalSyntax.source_rename;reflexivity. Qed.
Lemma source_subst P m u rho : subst_formula rho (source P m u)=source (subst_parameters rho P) (subst_term rho m) (subst_term rho u).
Proof. unfold source;rewrite ArithmeticRawReplacementTotalSyntax.source_subst;reflexivity. Qed.
Lemma source_bounded P m u : bounded (source P m u).
Proof. apply ArithmeticRawReplacementTotalSyntax.source_bounded. Qed.
Definition base_scoped P n k E:=ArithmeticRawReplacementTotalSyntax.base_scoped (total P) n k E.
Lemma base_scoped_rename P n k E rho : rename_formula rho (base_scoped P n k E)=base_scoped (rename_parameters rho P) (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold base_scoped;rewrite ArithmeticRawReplacementTotalSyntax.base_scoped_rename;reflexivity. Qed.
Lemma base_scoped_subst P n k E rho : subst_formula rho (base_scoped P n k E)=base_scoped (subst_parameters rho P) (subst_term rho n) (subst_term rho k) (subst_term rho E).
Proof. unfold base_scoped;rewrite ArithmeticRawReplacementTotalSyntax.base_scoped_subst;reflexivity. Qed.
Lemma base_scoped_bounded P n k E : bounded (base_scoped P n k E).
Proof. apply ArithmeticRawReplacementTotalSyntax.base_scoped_bounded. Qed.
Definition represented P d B E:=ArithmeticRawReplacementTotalSyntax.represented (total P) d B E.
Lemma represented_rename P d B E rho : rename_formula rho (represented P d B E)=represented (rename_parameters rho P) (rename_term rho d) (rename_term rho B) (rename_term rho E).
Proof. unfold represented;rewrite ArithmeticRawReplacementTotalSyntax.represented_rename;reflexivity. Qed.
Lemma represented_subst P d B E rho : subst_formula rho (represented P d B E)=represented (subst_parameters rho P) (subst_term rho d) (subst_term rho B) (subst_term rho E).
Proof. unfold represented;rewrite ArithmeticRawReplacementTotalSyntax.represented_subst;reflexivity. Qed.
Lemma represented_bounded P d B E : bounded (represented P d B E).
Proof. apply ArithmeticRawReplacementTotalSyntax.represented_bounded. Qed.
Definition env_scoped P n k E:=ArithmeticRawReplacementTotalSyntax.lifted_scoped (total P) n k E.
Lemma env_scoped_rename P n k E rho : rename_formula rho (env_scoped P n k E)=env_scoped (rename_parameters rho P) (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold env_scoped;rewrite ArithmeticRawReplacementTotalSyntax.lifted_scoped_rename;reflexivity. Qed.
Lemma env_scoped_subst P n k E rho : subst_formula rho (env_scoped P n k E)=env_scoped (subst_parameters rho P) (subst_term rho n) (subst_term rho k) (subst_term rho E).
Proof. unfold env_scoped;rewrite ArithmeticRawReplacementTotalSyntax.lifted_scoped_subst;reflexivity. Qed.
Lemma env_scoped_bounded P n k E : bounded (env_scoped P n k E).
Proof. apply ArithmeticRawReplacementTotalSyntax.lifted_scoped_bounded. Qed.
Definition aligned P d E F:=ArithmeticHereditaryNaturalitySetup.aligned (naturality P) d d E F.
Lemma aligned_rename P d E F rho : rename_formula rho (aligned P d E F)=aligned (rename_parameters rho P) (rename_term rho d) (rename_term rho E) (rename_term rho F).
Proof. unfold aligned;rewrite ArithmeticHereditaryNaturalitySetup.aligned_rename;rewrite naturality_rename;reflexivity. Qed.
Lemma aligned_subst P d E F rho : subst_formula rho (aligned P d E F)=aligned (subst_parameters rho P) (subst_term rho d) (subst_term rho E) (subst_term rho F).
Proof. unfold aligned;rewrite ArithmeticHereditaryNaturalitySetup.aligned_subst;rewrite naturality_subst;reflexivity. Qed.
Lemma aligned_bounded P d E F : bounded (aligned P d E F).
Proof. apply ArithmeticHereditaryNaturalitySetup.aligned_bounded. Qed.
Definition lifted F:=binary GExtend F (unary TVar Zero).
Lemma lifted_rename F rho : rename_term rho (lifted F)=lifted (rename_term rho F).
Proof. unfold lifted;rewrite binary_rename,unary_rename;reflexivity. Qed.
Lemma lifted_subst F rho : subst_term rho (lifted F)=lifted (subst_term rho F).
Proof. reflexivity. Qed.
Definition selected P d F:=BEx (completion_bound P)
 (And (target (rename_parameters Datatypes.S P) Natural [Var 0;shift_term d])
 (old (rename_parameters Datatypes.S P) ArithmeticHereditaryProgram.EnvGet [shift_term F;shift_term d;unary TVar (Var 0)])).
Lemma selected_bounded P d F : bounded (selected P d F).
Proof. apply bounded_ex,bounded_and;[apply target_bounded|apply old_bounded]. Qed.
Lemma selected_rename P d F rho : rename_formula rho (selected P d F)=selected (rename_parameters rho P) (rename_term rho d) (rename_term rho F).
Proof. unfold selected,BEx;cbn [rename_formula rename_term];rewrite target_rename,old_rename,parameters_shift;cbn [map];rewrite !rename_shift,unary_rename;reflexivity. Qed.
Lemma selected_subst P d F rho : subst_formula rho (selected P d F)=selected (subst_parameters rho P) (subst_term rho d) (subst_term rho F).
Proof. unfold selected,BEx;cbn [subst_formula subst_term];rewrite target_subst,old_subst,parameters_lift;cbn [map];rewrite !lift_shift;reflexivity. Qed.
Definition select G P d F a (HN:derives G (target P Natural [a;d]))
 (HG:derives G (old P ArithmeticHereditaryProgram.EnvGet [F;d;unary TVar a])) : derives G (selected P d F).
Proof.
 apply (ex_intro _ _ a);cbn [inst subst_formula subst_term replace_zero];rewrite target_subst,old_subst,parameters_inst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (completion_table P) (Succ (completion_bound P)) Natural [a;d] 0 HN)|apply and_intro;assumption].
Defined.

End ArithmeticRawInterchangeSyntax.

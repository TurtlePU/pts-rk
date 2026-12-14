(** An actual scoped input initializes its literal-support cap directly from
    its code, including every annotation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseArguments ArithmeticHornCases ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews
 ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticShiftNodesSyntax ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticWorkerBodySortSupport.
Module ArithmeticWorkerBodySortSeed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticHornCases.ArithmeticHornCases
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticScopeConstructors.ArithmeticScopeConstructors
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticCallBounds.ArithmeticCallBounds.
Definition propn S R V T K t n:=Imp (fact R (Succ S) Scope [n;t]) (Imp (Le t K) (ArithmeticWorkerBodySortSupport.fact V T K t)).
Definition row S R V T K t:=BAll S (propn (shift_term S) (shift_term R) (shift_term V) (shift_term T) (shift_term K) (shift_term t) (Var 0)).
Definition property S R V T K:=row (shift_term S) (shift_term R) (shift_term V) (shift_term T) (shift_term K) (Var 0).
Lemma prop_rename S R V T K t n f : rename_formula f (propn S R V T K t n)=propn (rename_term f S) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f K) (rename_term f t) (rename_term f n).
Proof. unfold propn;cbn [rename_formula];rewrite fact_rename,ArithmeticWorkerBodySortSupport.fact_rename;reflexivity. Qed.
Lemma prop_subst S R V T K t n f : subst_formula f (propn S R V T K t n)=propn (subst_term f S) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f K) (subst_term f t) (subst_term f n).
Proof. unfold propn;cbn [subst_formula];rewrite fact_subst,ArithmeticWorkerBodySortSupport.fact_subst;reflexivity. Qed.
Lemma row_rename S R V T K t f : rename_formula f (row S R V T K t)=row (rename_term f S) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f K) (rename_term f t).
Proof. unfold row,BAll;cbn [rename_formula rename_term];rewrite prop_rename,!rename_shift;reflexivity. Qed.
Lemma row_subst S R V T K t f : subst_formula f (row S R V T K t)=row (subst_term f S) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f K) (subst_term f t).
Proof. unfold row,BAll;cbn [subst_formula subst_term];rewrite prop_subst,!lift_shift;reflexivity. Qed.
Lemma row_bounded S R V T K t : bounded (row S R V T K t).
Proof. apply bounded_all,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma property_inst S R V T K t : inst t (property S R V T K)=row S R V T K t.
Proof. unfold property,inst;rewrite row_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename S R V T K f : rename_formula (lift_rename f) (property S R V T K)=property (rename_term f S) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f K).
Proof. unfold property;rewrite row_rename,!rename_shift;reflexivity. Qed.
Lemma past_property S R V T K : past (property S R V T K)=before (property (shift_term S) (shift_term R) (shift_term V) (shift_term T) (shift_term K)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use G S R V T K t n (I:derives G (row S R V T K t)) (sc:derives G (fact R (Succ S) Scope [n;t])) (B:derives G (Le t K)) : derives G (ArithmeticWorkerBodySortSupport.fact V T K t).
Proof. pose proof (all_elim _ _ n I) as F;unfold inst in F;cbn [subst_formula subst_term replace_zero] in F;rewrite prop_subst,!instantiate_shift_term in F.
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact F|apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Scope [n;t] 0 sc)]|exact sc]|exact B]. Defined.
Definition narrower G S R V T K t a n (I:derives G (before (property S R V T K) t)) (aT:derives G (Le (Succ a) t))
 (sc:derives G (fact R (Succ S) Scope [n;a])) (B:derives G (Le t K)) : derives G (ArithmeticWorkerBodySortSupport.fact V T K a).
Proof. pose proof (use_row _ _ _ _ I aT) as F;rewrite property_inst in F;exact (use _ _ _ _ _ _ _ _ F sc (transitive _ _ _ _ (forget_successor _ _ _ aT) B)). Defined.
Definition leaf G variable S R V T K t n (M:derives G (ArithmeticWorkerBodySortSupport.model V T))
 (room:derives G (Le (ArithmeticWorkerBodySortSupport.query K K) V)) (B:derives G (Le t K)) :
 branch (leaf_clause variable) G S R (Succ S) (invoke Scope [n;t]) (ArithmeticWorkerBodySortSupport.fact V T K t).
Proof.
 pose proof (push 3 S G _ M) as PM;unfold raise in PM;rewrite ArithmeticWorkerBodySortSupport.model_rename in PM.
 pose proof (push 3 S G _ B) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 3 S G _ room) as PR;unfold raise in PR;cbn [rename_formula] in PR;unfold ArithmeticWorkerBodySortSupport.query in PR;rewrite ArithmeticCallSyntax.invoke_rename in PR;cbn [map] in PR.
 unfold branch;rewrite leaf_size;unfold raise;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 match goal with |-derives ?J _=>pose proof (argument J (leaf_clause variable) R (Succ S) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 1 (leaf_head variable) (here _ _)) as ET end.
 rewrite leaf_size in ET;cbn [nth] in ET.
 eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticWorkerBodySortSupport.leaf _ _ _ variable);[relax PM| |]].
 - split;[apply eq_reflexivity|split;[exact ET|exact tt]].
 - destruct variable;[apply eq_reflexivity|]. eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply left_equality;[apply symmetry;exact ET|relax PB].
 - eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|eapply left_equality;[apply symmetry;exact ET|relax PB]]|relax PR].
Defined.
Definition node G q S R V T K t n (M:derives G (ArithmeticWorkerBodySortSupport.model V T))
 (room:derives G (Le (ArithmeticWorkerBodySortSupport.query K K) V)) (B:derives G (Le t K))
 (I:derives G (before (property S R V T K) t)) :
 branch (node_clause q) G S R (Succ S) (invoke Scope [n;t]) (ArithmeticWorkerBodySortSupport.fact V T K t).
Proof.
 pose proof (push 3 S G _ M) as PM;unfold raise in PM;rewrite ArithmeticWorkerBodySortSupport.model_rename in PM.
 pose proof (push 3 S G _ B) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 3 S G _ I) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 pose proof (push 3 S G _ room) as PR;unfold raise in PR;cbn [rename_formula] in PR;unfold ArithmeticWorkerBodySortSupport.query in PR;rewrite ArithmeticCallSyntax.invoke_rename in PR;cbn [map] in PR.
 unfold branch;rewrite node_size;unfold raise;rewrite ArithmeticWorkerBodySortSupport.fact_rename.
 match goal with |-derives ?J _=>
 pose proof (argument J (node_clause q) R (Succ S) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 (node_head q) (here _ _)) as ET;
 pose proof (first_scope J q R (Succ S) _ (here _ _)) as FA;pose proof (second_scope J q R (Succ S) _ (here _ _)) as FB end.
 rewrite node_size in ET;cbn [nth] in ET.
 eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticWorkerBodySortSupport.node _ _ _ q);[relax PM| | |]].
 - split;[apply eq_reflexivity|split;[exact ET|exact tt]].
 - eapply narrower;[relax PI|eapply right_equality;[exact ET|apply first_bound]|exact FA|relax PB].
 - eapply narrower;[relax PI|eapply right_equality;[exact ET|apply second_bound]|exact FB|relax PB].
 - eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|eapply left_equality;[apply symmetry;exact ET|relax PB]]|relax PR].
Defined.
Definition point_step G S R V T K t n (MS:derives G (model S R (Succ S))) (M:derives G (ArithmeticWorkerBodySortSupport.model V T))
 (room:derives G (Le (ArithmeticWorkerBodySortSupport.query K K) V)) (B:derives G (Le t K))
 (I:derives G (before (property S R V T K) t)) (sc:derives G (fact R (Succ S) Scope [n;t])) :
 derives G (ArithmeticWorkerBodySortSupport.fact V T K t).
Proof. eapply checker;[|exact MS|eapply and_left;exact sc|eapply and_right;exact sc].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G S R (Succ S) (invoke Scope [n;t]) (ArithmeticWorkerBodySortSupport.fact V T K t)).
 split;[exact (leaf _ false _ _ _ _ _ _ _ M room B)|].
 split;[exact (leaf _ true _ _ _ _ _ _ _ M room B)|].
 split;[exact (node _ PiNode _ _ _ _ _ _ _ M room B I)|].
 split;[exact (node _ LamNode _ _ _ _ _ _ _ M room B I)|].
 split;[exact (node _ AppNode _ _ _ _ _ _ _ M room B I)|exact tt].
Defined.
Definition at_step G S R V T K t (MS:derives G (model S R (Succ S))) (M:derives G (ArithmeticWorkerBodySortSupport.model V T))
 (room:derives G (Le (ArithmeticWorkerBodySortSupport.query K K) V)) (I:derives G (before (property S R V T K) t)) : derives G (row S R V T K t).
Proof.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerBodySortSupport.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite before_rename,property_rename in PI.
 pose proof (renaming _ _ Datatypes.S room) as PR;cbn [rename_formula] in PR;unfold ArithmeticWorkerBodySortSupport.query in PR;rewrite ArithmeticCallSyntax.invoke_rename in PR;cbn [map] in PR.
 apply all_intro,imp_intro,imp_intro,imp_intro;eapply point_step;[relax PS|relax PM|relax PR|apply here|relax PI|apply under,here].
Defined.
Definition seed G S R V T K t n (MS:derives G (model S R (Succ S))) (M:derives G (ArithmeticWorkerBodySortSupport.model V T))
 (room:derives G (Le (ArithmeticWorkerBodySortSupport.query K K) V)) (B:derives G (Le t K)) (sc:derives G (fact R (Succ S) Scope [n;t])) :
 derives G (ArithmeticWorkerBodySortSupport.fact V T K t).
Proof.
 assert (all:derives G (All (property S R V T K))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|].
   pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
   pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerBodySortSupport.model_rename in PM.
   pose proof (renaming _ _ Datatypes.S room) as PR;cbn [rename_formula] in PR;unfold ArithmeticWorkerBodySortSupport.query in PR;rewrite ArithmeticCallSyntax.invoke_rename in PR;cbn [map] in PR.
   apply all_intro,imp_intro;eapply at_step;[relax PS|relax PM|relax PR|rewrite <-past_property;apply here]. }
 pose proof (all_elim _ _ t all) as X;rewrite property_inst in X;exact (use _ _ _ _ _ _ _ _ X sc B).
Defined.
End ArithmeticWorkerBodySortSeed.
Print Assumptions ArithmeticWorkerBodySortSeed.seed.

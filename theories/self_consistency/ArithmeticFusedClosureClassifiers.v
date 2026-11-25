(** One logarithmic index controls captured classifiers as well as their
    environment. Initial bounded rows give this invariant; a target Shift
    advances the same index by one. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedClosureBudget ArithmeticFusedRankOneReplaySyntax ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly
 ArithmeticVariableListBounds ArithmeticCallEnvelope ArithmeticShiftPolynomial ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedZeroBinderBudget ArithmeticEnvironmentLiftBudget ArithmeticFusedAtomicAppendBudget.
Module ArithmeticFusedClosureClassifiers.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Definition point O K m q k C n E i A V:=Imp (Le (Succ i) k) (Imp (ArithmeticTypedEnvironmentSyntax.lookup O C i A)
 (Imp (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E A V) (stored (val m) q V))).
Definition box O K:=Add (syntax_bound O) (worker_bound K).
Definition all O K m q k C n E:=alls 3 (box O K)
 (point (up_parameters 3 O) (up_parameters 3 K) (up 3 m) (up 3 q) (up 3 k) (up 3 C) (up 3 n) (up 3 E) (Var 2) (Var 1) (Var 0)).
Lemma point_ren O K m q k C n E i A V f:rename_formula f (point O K m q k C n E i A V)=point
 (rename_parameters f O) (rename_parameters f K) (rename_term f m) (rename_term f q) (rename_term f k)
 (rename_term f C) (rename_term f n) (rename_term f E) (rename_term f i) (rename_term f A) (rename_term f V).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename,
 ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren;reflexivity. Qed.
Lemma point_sub O K m q k C n E i A V f:subst_formula f (point O K m q k C n E i A V)=point
 (subst_parameters f O) (subst_parameters f K) (subst_term f m) (subst_term f q) (subst_term f k)
 (subst_term f C) (subst_term f n) (subst_term f E) (subst_term f i) (subst_term f A) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lookup_subst,
 ArithmeticTypedEnvironmentSyntax.replaced_subst,ArithmeticFusedClosureBudget.stored_sub,ArithmeticFusedAtomicAppendBudget.sibling_sub;reflexivity. Qed.
Lemma all_ren O K m q k C n E f:rename_formula f (all O K m q k C n E)=all (rename_parameters f O) (rename_parameters f K)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f E).
Proof. unfold all;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma all_sub O K m q k C n E f:subst_formula f (all O K m q k C n E)=all (subst_parameters f O) (subst_parameters f K)
 (subst_term f m) (subst_term f q) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f E).
Proof. unfold all;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma all_bounded O K m q k C n E:bounded (all O K m q k C n E).
Proof. apply alls_bounded;unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lookup_bounded|
 apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|apply ArithmeticFusedClosureBudget.stored_bounded]]]. Qed.
Definition use G O K m q k C n E i A V (H:derives G (all O K m q k C n E))
 (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RE:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E A V)):
 derives G (stored (val m) q V).
Proof.
 pose (a:=fun j=>match j with 0=>V|1=>A|_=>i end).
 assert (B:forall j,j<3->derives G (Le (a j) (box O K))).
 { intros [|[|[|j]]] hj;try lia;unfold a.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;n;E;A;V] 4 RE)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 2 LK)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 1 LK)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G (box O K) _ a B H) as P.
 rewrite point_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in P;cbn [subst_term] in P.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ P BI) LK) RE).
Defined.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Definition initial_point G O P Q K L m q k C n D E i A V
 (MK:derives G (conditions K))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q K L Zero k C n D Zero k C n D E))
 (BL:derives G (Le L (val m))) (BI:derives G (Le (Succ i) k))
 (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RE:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E A V)):
 derives G (stored (val m) q V).
Proof.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries G O P Q K L Zero k C n D Zero k C n D E i A
 (and_right _ _ _ (and_right _ _ _ HE)) BI LK) as EX.
 pose proof (push 2 L G _ MK) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 L G _ RE) as PR;unfold raise in PR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PR.
 pose proof (push 2 L G _ BL) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticFusedRankOneReplaySyntax.sibling_ren in PB.
 eapply (eliminate 2 L);[|exact EX];unfold raise;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
 pose (K':=up_parameters 2 K).
 eapply (ArithmeticFusedClosureBudget.equal _ (val (up 2 m)) (up 2 q) (Var 0) (up 2 V)).
 - eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker K') Zero (up 2 n) (up 2 E) (up 2 A) (Var 0) (up 2 V));
   [exact (ArithmeticFusedBinderAssembly.functional _ K' (under _ _ _ PM))|eapply and_left;eapply and_right;apply here|apply under;exact PR].
 - apply ArithmeticVariableListBounds.field_envelope;eapply transitive;
   [apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 0 ltac:(lia))|apply under;exact PB].
Defined.
Definition initial G O P Q K L m q k C n D E
 (MK:derives G (conditions K))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment O P Q K L Zero k C n D Zero k C n D E))
 (BL:derives G (Le L (val m))):derives G (all O K m q k C n E).
Proof.
 pose proof (push 3 (box O K) G _ MK) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (box O K) G _ HE) as PE;unfold raise in PE;rewrite ArithmeticSupportedEnvironmentSyntax.environment_rename in PE.
 pose proof (push 3 (box O K) G _ BL) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticFusedRankOneReplaySyntax.sibling_ren in PB.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (initial_point _ (up_parameters 3 O) (ArithmeticTypingOffsetParameters.up_parameters 3 P)
 (ArithmeticTypingOffsetParameters.up_parameters 3 Q) (up_parameters 3 K) (up 3 L) (up 3 m) (up 3 q) (up 3 k)
 (up 3 C) (up 3 n) (up 3 D) (up 3 E) (Var 2) (Var 1) (Var 0));
 [do 3 apply under;exact PM|do 3 apply under;exact PE|do 3 apply under;exact PB|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition bound G O K m q k C n E i A V (H:derives G (all O K m q k C n E))
 (BQ:derives G (Le q m)) (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RE:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E A V)):
 derives G (Le V (ArithmeticFusedAtomicAppendBudget.budget m)).
Proof. exact (ArithmeticFusedClosureBudget.bound G m q V BQ (use G O K m q k C n E i A V H BI LK RE)). Defined.
Definition shifted G O K m q k C n E i A V Y (MK:derives G (conditions K))
 (H:derives G (all O K m q k C n E)) (BQ:derives G (Le (Succ q) m))
 (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RE:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E A V))
 (SH:derives G (ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) ArithmeticCheckerProgram.Shift [Zero;V;Y])):
 derives G (And (stored (val m) (Succ q) Y) (Le Y (ArithmeticFusedAtomicAppendBudget.budget m))).
Proof.
 pose proof (ArithmeticFusedClosureBudget.term_shift G (syntax_bound K) (syntax_table K) (val m) q Zero V Y
 (original_model _ _ MK) SH (use G O K m q k C n E i A V H BI LK RE)) as HY.
 apply and_intro;[exact HY|exact (ArithmeticFusedClosureBudget.bound G m (Succ q) Y BQ HY)].
Defined.
End ArithmeticFusedClosureClassifiers.
Print Assumptions ArithmeticFusedClosureClassifiers.initial.
Print Assumptions ArithmeticFusedClosureClassifiers.bound.
Print Assumptions ArithmeticFusedClosureClassifiers.shifted.

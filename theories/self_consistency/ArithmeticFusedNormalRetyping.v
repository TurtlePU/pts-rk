(** Course-of-values retyping of normal sorted outputs in a prescribed
    smaller observer. The context may be extended on descent. Its code
    retains a single elementary bound throughout a branch. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedWorkerRow
 ArithmeticFusedSpineLength ArithmeticFusedSpineIteration ArithmeticFusedSpineBudget ArithmeticFusedSpineProductGrades ArithmeticEnvironmentCodeBudget
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticOffsetContextData ArithmeticAdditionOrder ArithmeticCallBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticBinaryConstructors ArithmeticEnvironmentCodeSyntax.
Module ArithmeticFusedNormalRetyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation natf:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sort:=ArithmeticTypedSourcePackets.sort.
Local Abbreviation entry:=ArithmeticFusedSpineLength.entry.
Local Abbreviation ext:=(binary GExtend).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition width S:=Add (normal_bound S) (syntax_bound S).
Definition frame w root t n D:=And (Le (Add n t) root) (entry w root n D).
Definition input S K w root r t n D a av:=And (frame w root t n D) (And (Le av r) (And (natf S a av) (And (wf K n D)
 (And (normal S n t) (typing S n D t (sort a)))))).
Definition point S K w root r t n D a av:=Imp (input S K w root r t n D a av) (typed K n D t (sort a)).
Definition row S K w root r t:=alls 4 (width S)
 (point (up_parameters 4 S) (up_parameters 4 K) (up 4 w) (up 4 root) (up 4 r) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property S K w root r:=row (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S K) (shift_term w) (shift_term root) (shift_term r) (Var 0).
Definition width_ren S f:rename_term f (width S)=width (rename_parameters f S). Proof. reflexivity. Qed.
Definition width_sub S f:subst_term f (width S)=width (subst_parameters f S). Proof. reflexivity. Qed.
Lemma frame_ren w root t n D g:rename_formula g (frame w root t n D)=frame (rename_term g w) (rename_term g root) (rename_term g t) (rename_term g n) (rename_term g D).
Proof. unfold frame,entry;cbn [rename_formula rename_term];rewrite ArithmeticEnvironmentCodeBudget.result_rename,ArithmeticFusedSpineIteration.seed_ren;reflexivity. Qed.
Lemma frame_sub w root t n D g:subst_formula g (frame w root t n D)=frame (subst_term g w) (subst_term g root) (subst_term g t) (subst_term g n) (subst_term g D).
Proof. unfold frame,entry;cbn [subst_formula subst_term];rewrite ArithmeticEnvironmentCodeBudget.result_subst,ArithmeticFusedSpineBudget.seed_sub;reflexivity. Qed.
Lemma input_ren S K w root r t n D a av f:rename_formula f (input S K w root r t n D a av)=input (rename_parameters f S) (rename_parameters f K) (rename_term f w)
 (rename_term f root) (rename_term f r) (rename_term f t) (rename_term f n) (rename_term f D) (rename_term f a) (rename_term f av).
Proof. unfold input,natf,wf,sort;cbn [rename_formula];rewrite frame_ren,!ArithmeticCheckerFacts.fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename,typing_rename,
 ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma input_sub S K w root r t n D a av f:subst_formula f (input S K w root r t n D a av)=input (subst_parameters f S) (subst_parameters f K) (subst_term f w)
 (subst_term f root) (subst_term f r) (subst_term f t) (subst_term f n) (subst_term f D) (subst_term f a) (subst_term f av).
Proof. unfold input,natf,wf,sort;cbn [subst_formula];rewrite frame_sub,!ArithmeticCheckerFacts.fact_subst,ArithmeticHereditaryNormalSyntax.normal_subst,typing_subst;
 reflexivity. Qed.
Lemma point_ren S K w root r t n D a av f:rename_formula f (point S K w root r t n D a av)=point (rename_parameters f S) (rename_parameters f K) (rename_term f w)
 (rename_term f root) (rename_term f r) (rename_term f t) (rename_term f n) (rename_term f D) (rename_term f a) (rename_term f av).
Proof. unfold point,sort;cbn [rename_formula];rewrite input_ren,ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_sub S K w root r t n D a av f:subst_formula f (point S K w root r t n D a av)=point (subst_parameters f S) (subst_parameters f K) (subst_term f w)
 (subst_term f root) (subst_term f r) (subst_term f t) (subst_term f n) (subst_term f D) (subst_term f a) (subst_term f av).
Proof. unfold point,typed,sort;cbn [subst_formula];rewrite input_sub,typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst;reflexivity. Qed.
Lemma row_bounded S K w root r t:bounded (row S K w root r t).
Proof. unfold row,point,input,frame,entry,ArithmeticEnvironmentCodeBudget.result,ArithmeticRawExponentBudget.result,ArithmeticFusedCompactVariableOrigin.typed;
 apply alls_bounded;repeat first [apply bounded_imp|apply bounded_and|apply typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor].
Qed.
Lemma row_ren S K w root r t f:rename_formula f (row S K w root r t)=row (rename_parameters f S) (rename_parameters f K) (rename_term f w) (rename_term f root) (rename_term f r) (rename_term f t).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename,width_ren;reflexivity. Qed.
Lemma row_sub S K w root r t f:subst_formula f (row S K w root r t)=row (subst_parameters f S) (subst_parameters f K) (subst_term f w) (subst_term f root) (subst_term f r) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up,width_sub;reflexivity. Qed.
Lemma property_inst S K w root r t:inst t (property S K w root r)=row S K w root r t.
Proof. unfold inst,property;rewrite row_sub,!parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_ren S K w root r f:rename_formula (lift_rename f) (property S K w root r)=property (rename_parameters f S) (rename_parameters f K) (rename_term f w) (rename_term f root) (rename_term f r).
Proof. unfold property;rewrite row_ren,!parameters_shift,!rename_shift;reflexivity. Qed.
Lemma prior_ren S K w root r t f:rename_formula f (before (property S K w root r) t)=before (property (rename_parameters f S) (rename_parameters f K)
 (rename_term f w) (rename_term f root) (rename_term f r)) (rename_term f t).
Proof. rewrite before_rename,property_ren;reflexivity. Qed.
Definition earlier G S K w root r t s n D a av (IH:derives G (before (property S K w root r) t)) (LT:derives G (Le (Succ s) t))
 (H:derives G (input S K w root r s n D a av)):derives G (typed K n D s (sort a)).
Proof.
 pose proof (ArithmeticPrefixRules.use_row _ _ _ _ IH LT) as C;rewrite property_inst in C.
 assert (HF:derives G (typing S n D s (sort a))) by (get H). assert (NG:derives G (natf S a av)) by (get H).
 pose (vs:=fun i:nat=>match i with 0=>av|1=>a|2=>D|_=>n end).
 assert (bound:forall i,i<4->derives G (Le (vs i) (width S))).
 { intros [|[|[|[|i]]]] V;try lia.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [a;av] 1 NG)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ Natural [a;av] 0 NG)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [n;D;s;sort a] 1 HF)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [n;D;s;sort a] 0 HF)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G (width S) _ vs bound C) as P;rewrite point_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in P;exact (imp_elim _ _ _ P H).
Defined.
Definition bounds G w root t n D (F:derives G (frame w root t n D)):derives G (And (Le n root) (And (Le t root) (Le D (ArithmeticFusedSpineLength.limit w root)))).
Proof. assert (J:derives G (ArithmeticFusedSpineLength.state w root n t D D)) by (apply and_intro;[get F|apply and_intro;get F]).
 pose proof (ArithmeticFusedSpineLength.values _ _ _ _ _ _ _ J) as V. apply and_intro;[get V|apply and_intro;[eapply and_left;eapply and_right;exact V|do 3 eapply and_right;exact V]].
Defined.
Definition smaller G w root t s n D (LT:derives G (Le (Succ s) t)) (F:derives G (frame w root t n D)):derives G (frame w root s n D).
Proof. apply and_intro;[eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor;exact LT|get F]|get F]. Defined.
Definition binder G w root t A b n D (B:derives G (Le (Succ b) t)) (S:derives G (Le (Succ A) t)) (F:derives G (frame w root t n D)):
 derives G (frame w root b (Succ n) (ext D A)).
Proof.
 assert (J:derives G (ArithmeticFusedSpineLength.state w root n t D D)) by (apply and_intro;[get F|apply and_intro;get F]).
 assert (BA:derives G (Le A (ArithmeticFusedSpineLength.base w root))) by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact S|eapply transitive;[eapply and_left;eapply and_right;exact (bounds _ _ _ _ _ _ F)|apply ArithmeticAdditionCancellation.extend_right]]).
 pose proof (ArithmeticFusedSpineLength.descend _ _ _ _ _ _ _ _ _ _ J B BA BA) as V. apply and_intro;[get V|do 2 eapply and_right;exact V].
Defined.
End ArithmeticFusedNormalRetyping.
Print Assumptions ArithmeticFusedNormalRetyping.earlier.
Print Assumptions ArithmeticFusedNormalRetyping.binder.

(** All three certificate forms imply contextual reduction between their exact endpoints. The induction is on the original certificate code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
  ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackScopeSyntax ArithmeticWorkerBodyParallelProgram.
Module ArithmeticReadbackBetaSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Definition point q V W T Z n t d u:=Imp (fact T (Succ V) (slot (operation q)) [n;t;d;u]) (reach W Z n t u).
Definition one q V W T Z d:=alls 3 V (point q (up 3 V) (up 3 W) (up 3 T) (up 3 Z) (Var 2) (Var 1) (up 3 d) (Var 0)).
Definition joint V W T Z d:=And (one WeakRead V W T Z d) (And (one NormalRead V W T Z d) (one AtomicRead V W T Z d)).
Definition property V W T Z:=joint (shift_term V) (shift_term W) (shift_term T) (shift_term Z) (Var 0).
Lemma joint_bounded V W T Z d:bounded (joint V W T Z d).
Proof. unfold joint;apply bounded_and;[|apply bounded_and];apply alls_bounded,bounded_imp;apply fact_bounded. Qed.
Lemma point_rename q V W T Z n t d u f:rename_formula f (point q V W T Z n t d u)=point q (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f Z) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma one_rename q V W T Z d f:rename_formula f (one q V W T Z d)=one q (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f Z) (rename_term f d).
Proof. unfold one;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma joint_rename V W T Z d f:rename_formula f (joint V W T Z d)=joint (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f Z) (rename_term f d).
Proof. unfold joint;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma point_subst q V W T Z n t d u f:subst_formula f (point q V W T Z n t d u)=point q (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f Z) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma one_subst q V W T Z d f:subst_formula f (one q V W T Z d)=one q (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f Z) (subst_term f d).
Proof. unfold one;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma joint_subst V W T Z d f:subst_formula f (joint V W T Z d)=joint (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f Z) (subst_term f d).
Proof. unfold joint;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst V W T Z d:inst d (property V W T Z)=joint V W T Z d.
Proof. unfold inst,property;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W T Z f:rename_formula (lift_rename f) (property V W T Z)=property (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f Z).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Definition choose G q V W T Z d (H:derives G (joint V W T Z d)):derives G (one q V W T Z d).
Proof. destruct q;[eapply and_left|eapply and_left;eapply and_right|do 2 eapply and_right];exact H. Defined.
Definition use G q V W T Z n t d u (H:derives G (one q V W T Z d)) (F:derives G (fact T (Succ V) (slot (operation q)) [n;t;d;u])):derives G (reach W Z n t u).
Proof. pose (a:=fun i:nat=>match i with 0=>u|1=>t|_=>n end).
 assert (B:forall i,i<3->derives G (Le (a i) V)).
 {intros [|[|[|i]]] Hi;[exact (reflects _ _ _ (field_bound G T (Succ V) _ [n;t;d;u] 3 F))|exact (reflects _ _ _ (field_bound G T (Succ V) _ [n;t;d;u] 1 F))|exact (reflects _ _ _ (field_bound G T (Succ V) _ [n;t;d;u] 0 F))|lia]. }
 pose proof (assigned 3 G V _ a B H) as P;rewrite point_subst,!assign_up in P;exact (imp_elim _ _ _ P F). Defined.
Definition child G q V W T Z n t d u D (I:derives G (before (property V W T Z) D)) (B:derives G (Le (Succ d) D))
 (F:derives G (fact T (Succ V) (slot (operation q)) [n;t;d;u])):derives G (reach W Z n t u).
Proof. pose proof (use_row G _ _ _ I B) as P;rewrite property_inst in P;exact (use _ q _ _ _ _ _ _ _ _ (choose _ q _ _ _ _ _ P) F). Defined.
End ArithmeticReadbackBetaSyntax.
Print Assumptions ArithmeticReadbackBetaSyntax.child.

From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion ArithmeticClauseRenaming ArithmeticPrefixRules ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks.
Module ArithmeticReadbackParallelInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Import ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks.
Definition point p b n t d u:=Imp (read p b n t d u) (row p b n t u).
Definition one (p:nat->term) b d:=alls 3 (p 0) (point (ren (fun i=>3+i) p) b (Var 2) (Var 1) (up 3 d) (Var 0)).
Definition joint p d:=And (one p true d) (one p false d).
Definition property p:=joint (ren S p) (Var 0).
Lemma point_ext p q b n t d u (E:forall j,p j=q j):point p b n t d u=point q b n t d u.
Proof. unfold point,read;rewrite (E 0),(E 1),(row_ext p q b n t u E);reflexivity. Qed.
Lemma joint_ext p q d (E:forall j,p j=q j):joint p d=joint q d.
Proof. unfold joint,one;rewrite (E 0);f_equal;f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma point_rename p b n t d u f:rename_formula f (point p b n t d u)=point (ren f p) b (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite read_rename,row_rename;reflexivity. Qed.
Lemma one_rename p b d f:rename_formula f (one p b d)=one (ren f p) b (rename_term f d).
Proof. unfold one;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma joint_rename p d f:rename_formula f (joint p d)=joint (ren f p) (rename_term f d). Proof. unfold joint;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma point_subst p b n t d u f:subst_formula f (point p b n t d u)=point (sub f p) b (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold point,read;cbn [subst_formula];rewrite fact_subst,row_subst;reflexivity. Qed.
Lemma one_subst p b d f:subst_formula f (one p b d)=one (sub f p) b (subst_term f d).
Proof. unfold one;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma joint_subst p d f:subst_formula f (joint p d)=joint (sub f p) (subst_term f d). Proof. unfold joint;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst p d:inst d (property p)=joint p d.
Proof. unfold inst,property;rewrite joint_subst;apply joint_ext;intro j;apply instantiate_shift_term. Qed.
Lemma property_rename p f:rename_formula (lift_rename f) (property p)=property (ren f p).
Proof. unfold property;rewrite joint_rename;apply joint_ext;intro j;apply rename_shift. Qed.
Lemma joint_bounded p d:bounded (joint p d). Proof. unfold joint,one,point,read;apply bounded_and;apply alls_bounded,bounded_imp;first [apply fact_bounded|apply row_bounded]. Qed.
Definition select G p b d (H:derives G (joint p d)):derives G (one p b d). Proof. destruct b;[eapply and_left|eapply and_right];exact H. Defined.
Definition apply_one G p b n t d u (H:derives G (one p b d)) (F:derives G (read p b n t d u)):derives G (row p b n t u).
Proof.
 pose (a:=fun i:nat=>match i with 0=>u|1=>t|_=>n end).
 assert (B:forall i,i<3->derives G (Le (a i) (p 0))).
 {intros [|[|[|i]]] Hi;[exact (reflects _ _ _ (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;u] 3 F))|exact (reflects _ _ _ (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;u] 1 F))|exact (reflects _ _ _ (field_bound G (p 1) (Succ(p 0)) _ [n;t;d;u] 0 F))|lia]. }
 pose proof (assigned 3 G _ _ a B H) as P;rewrite point_subst,assign_up,(point_ext _ p _ _ _ _ _ (fun j=>assign_up 3 a (p j))) in P;exact (imp_elim _ _ _ P F).
Defined.
Definition child G p b n t d u D (I:derives G (before (property p) D)) (B:derives G (Le (Succ d) D)) (F:derives G (read p b n t d u)):derives G (row p b n t u).
Proof. pose proof (use_row G _ _ _ I B) as P;rewrite property_inst in P;exact (apply_one _ _ _ _ _ _ _ (select _ _ b _ P) F). Defined.
End ArithmeticReadbackParallelInduction.
Print Assumptions ArithmeticReadbackParallelInduction.child.

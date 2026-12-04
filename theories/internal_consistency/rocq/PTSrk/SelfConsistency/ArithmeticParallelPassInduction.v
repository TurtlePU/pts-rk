(** A bottom-up parallel beta pass is total on every original scoped term. All structural branches share the same finite tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermNodesProgram ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticParallelPassBounds ArithmeticBoundedTermNodes ArithmeticWorkerBodySortCodeSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassData ArithmeticPairDeductions ArithmeticReplacementNodeAssembly ArithmeticMultiplicationLaws ArithmeticNormalConstructors ArithmeticScopeConstructors ArithmeticTermNodesBounds.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassNodes ArithmeticParallelBetaCounts ArithmeticParallelSortSubstitution ArithmeticExistingRawSubstitution ArithmeticScopeViews ArithmeticSubstitutionScope ArithmeticWorkerBodyRankOneCounts ArithmeticWorkerBodySortViews ArithmeticModelCarrier ArithmeticSubstitutionNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassBeta ArithmeticHornCases ArithmeticClauseArguments ArithmeticCheckerInversion.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassShapes ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticDomainDeductions.
Module ArithmeticParallelPassInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Import ArithmeticParallelPassData.ArithmeticParallelPassData.
Import ArithmeticParallelPassNodes.ArithmeticParallelPassNodes.
Import ArithmeticHornCases.ArithmeticHornCases ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticClauseFormula.ArithmeticClauseFormula.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules.

Local Notation pass_result:=ArithmeticParallelPassData.next.
Definition point w p t n:=Imp (Le (Add n t) w) (Imp (scope w p n t) (pass_result w p n t)).
Definition at_code w p t:=BAll w (point (shift_term w) (acted Datatypes.S p) (shift_term t) (Var 0)).
Definition property w p:=at_code (shift_term w) (acted Datatypes.S p) (Var 0).
Definition act_sub f (p:nat->term) j:=subst_term f (p j).
Lemma next_ext w p q n t (E:forall i,p i=q i):pass_result w p n t=pass_result w q n t.
Proof. unfold ArithmeticParallelPassData.next,BEx;f_equal;f_equal;apply point_ext;intro j;unfold acted;rewrite E;reflexivity. Qed.
Lemma point_ext' w p q t n (E:forall i,p i=q i):point w p t n=point w q t n.
Proof. unfold point,scope;rewrite (E 2),(next_ext _ _ _ _ _ E);reflexivity. Qed.
Lemma point_rename w p t n f:rename_formula f (point w p t n)=point (rename_term f w) (acted f p) (rename_term f t) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite scope_rename,ArithmeticParallelPassData.next_rename;reflexivity. Qed.
Lemma point_subst w p t n f:subst_formula f (point w p t n)=point (subst_term f w) (act_sub f p) (subst_term f t) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite scope_subst,ArithmeticParallelPassData.next_subst;reflexivity. Qed.
Lemma at_rename w p t f:rename_formula f (at_code w p t)=at_code (rename_term f w) (acted f p) (rename_term f t).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;f_equal;f_equal;apply point_ext';intro j;unfold acted;apply rename_shift. Qed.
Lemma at_subst w p t f:subst_formula f (at_code w p t)=at_code (subst_term f w) (act_sub f p) (subst_term f t).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite point_subst,!ArithmeticDigitSubstitution.lift_shift;f_equal;f_equal;apply point_ext';intro j;unfold acted,act_sub;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma at_ext w p q t (E:forall i,p i=q i):at_code w p t=at_code w q t.
Proof. unfold at_code,BAll;f_equal;f_equal;apply point_ext';intro j;unfold acted;rewrite E;reflexivity. Qed.
Lemma property_inst w p t:inst t (property w p)=at_code w p t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;apply at_ext;intro j;unfold act_sub,acted;apply instantiate_shift_term. Qed.
Lemma property_rename w p f:rename_formula (lift_rename f) (property w p)=property (rename_term f w) (acted f p).
Proof. unfold property;rewrite at_rename,rename_shift;apply at_ext;intro j;unfold acted;apply rename_shift. Qed.
Lemma bounded_property w p:bounded (property w p).
Proof. unfold property,at_code,point;apply bounded_all,bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply next_bounded]]. Qed.
Definition use_at G w p t n (H:derives G (at_code w p t)) (B:derives G (Le (Add n t) w)) (S:derives G (scope w p n t)):derives G (pass_result w p n t).
Proof. pose proof (all_elim _ _ n H) as D;unfold inst in D;cbn [subst_formula subst_term replace_zero] in D;rewrite point_subst,!instantiate_shift_term in D.
 assert (E:forall i,act_sub (replace_zero n) (acted Datatypes.S p) i=p i) by (intro i;apply instantiate_shift_term).
 rewrite (point_ext' _ _ _ _ _ E) in D;eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact D|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]]|exact B]|exact S].
Defined.
Definition next_equal G w p n t u (E:derives G (Eq t u)) (H:derives G (pass_result w p n t)):derives G (pass_result w p n u).
Proof.
 pose proof (eq_subst G t u (pass_result (shift_term w) (acted Datatypes.S p) (shift_term n) (Var 0))) as F;unfold inst in F;rewrite !ArithmeticParallelPassData.next_subst,!instantiate_shift_term in F.
 assert (K:forall j,subst_term (replace_zero t) (acted Datatypes.S p j)=p j) by (intro j;apply instantiate_shift_term).
 assert (L:forall j,subst_term (replace_zero u) (acted Datatypes.S p j)=p j) by (intro j;apply instantiate_shift_term).
 rewrite (next_ext _ _ _ _ _ K),(next_ext _ _ _ _ _ L) in F;exact (F E H).
Defined.
Definition with_left G w p q n f u F (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary (tag q) f u) w))
 (L:derives G (all_data w p n f F)) (R:derives G (pass_result w p (ArithmeticBinaryConstructors.next q n) u)):derives G (pass_result w p n (binary (tag q) f u)).
Proof.
 apply (open_result _ _ _ _ _ _ R);intros J h U m RR;rewrite ArithmeticBinaryConstructors.next_rename in RR;
 pose proof (m _ M) as M1;rewrite ready_rename in M1;pose proof (m _ N) as N1;pose proof (m _ B) as B1;cbn [rename_formula] in B1;rewrite binary_rename in B1.
 pose proof (m _ L) as L1;rewrite all_data_rename in L1;rewrite ArithmeticParallelPassData.next_rename,binary_rename.
 destruct q;[exact (binder _ _ _ false _ _ _ _ _ M1 N1 B1 L1 RR)|exact (binder _ _ _ true _ _ _ _ _ M1 N1 B1 L1 RR)|exact (ArithmeticParallelPassShapes.apply_head _ _ _ _ _ _ _ _ M1 N1 B1 L1 RR)].
Defined.
Definition binary_step G w p q n f u (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary (tag q) f u) w))
 (L:derives G (pass_result w p n f)) (R:derives G (pass_result w p (ArithmeticBinaryConstructors.next q n) u)):derives G (pass_result w p n (binary (tag q) f u)).
Proof.
 apply (open_result _ _ _ _ _ _ L);intros J h F m LL;pose proof (m _ M) as M1;rewrite ready_rename in M1;pose proof (m _ N) as N1;pose proof (m _ B) as B1;cbn [rename_formula] in B1;rewrite binary_rename in B1.
 pose proof (m _ R) as R1;rewrite ArithmeticParallelPassData.next_rename,ArithmeticBinaryConstructors.next_rename in R1;rewrite ArithmeticParallelPassData.next_rename,binary_rename.
 exact (with_left _ _ _ q _ _ _ _ M1 N1 B1 LL R1).
Defined.
Definition child G w p t a n (I:derives G (before (property w p) t)) (A:derives G (Le (Succ a) t)) (B:derives G (Le (Add n a) w)) (S:derives G (scope w p n a)):derives G (pass_result w p n a).
Proof. pose proof (use_row _ _ _ _ I A) as J;rewrite property_inst in J;exact (use_at _ _ _ _ _ J B S). Defined.
Definition right_size G q n f u:derives G (Le (Add (ArithmeticBinaryConstructors.next q n) u) (Add n (binary (tag q) f u))).
Proof.
 destruct q;cbn [ArithmeticBinaryConstructors.next];[| |apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,second_bound].
 all:eapply left_equality;[|apply ArithmeticAdditionOrder.right_monotone,second_bound];eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor].
Defined.
Definition node G w p q n t f u (M:derives G (ready w p)) (I:derives G (before (property w p) t)) (E:derives G (Eq t (binary (tag q) f u))) (B:derives G (Le (Add n (binary (tag q) f u)) w))
 (S:derives G (scope w p n (binary (tag q) f u))):derives G (pass_result w p n (binary (tag q) f u)).
Proof.
 assert (C:derives G (And (scope w p n f) (scope w p (ArithmeticBinaryConstructors.next q n) u))).
 {eapply (ArithmeticScopeViews.node_children _ q);[do 2 eapply and_right in M;eapply and_left;exact M|exact S]. }
 eapply binary_step;[exact M|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]| |].
 - eapply child;[exact I|eapply right_equality;[apply symmetry;exact E|apply first_bound]|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,first_bound|exact B]|eapply and_left;exact C].
 - eapply child;[exact I|eapply right_equality;[apply symmetry;exact E|apply second_bound]|eapply transitive;[apply right_size|exact B]|eapply and_right;exact C].
Defined.
Definition step G w p n t (M:derives G (ready w p)) (I:derives G (before (property w p) t)) (B:derives G (Le (Add n t) w)) (S:derives G (scope w p n t)):
 derives G (pass_result w p n t).
Proof.
 eapply (ArithmeticParallelPassShapes.inspect G (scopes w) (p 2) n t);[eapply and_left;do 2 eapply and_right;exact M|exact S|].
 intros J h c a b m E;pose proof (m _ M) as M1;rewrite ready_rename in M1;pose proof (m _ I) as I1;rewrite before_rename,property_rename in I1;pose proof (m _ B) as B1;cbn [rename_formula rename_term] in B1.
 pose proof (m _ S) as S1;rewrite scope_rename in S1;pose proof (left_equality _ _ _ _ (addition_right _ _ _ (rename_term h n) E) B1) as BB.
 pose proof (ArithmeticCheckerFacts.two_equal J _ _ Scope _ _ _ _ (eq_reflexivity _ _) E S1) as SS.
 rewrite ArithmeticParallelPassData.next_rename;eapply next_equal;[apply symmetry;exact E|];destruct c as [var|q].
 - eapply leaf;[exact M1|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact BB]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact BB]|exact SS].
 - exact (node _ _ _ q _ _ _ _ M1 I1 E BB SS).
Defined.
Definition node_property G w p t (M:derives G (ready w p)) (I:derives G (before (property w p) t)):derives G (at_code w p t).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as M1;rewrite ready_rename in M1;pose proof (renaming _ _ Datatypes.S I) as I1;rewrite before_rename,property_rename in I1.
 apply all_intro,imp_intro,imp_intro,imp_intro;eapply step;[do 3 apply under;exact M1|do 3 apply under;exact I1|apply under,here|apply here].
Defined.
Theorem total G w p n t (M:derives G (ready w p)) (B:derives G (Le (Add n t) w)) (S:derives G (scope w p n t)):derives G (pass_result w p n t).
Proof.
 assert (I:derives G (All (property w p))).
 {apply ArithmeticStrongInduction.course_of_values;[apply bounded_property|pose proof (renaming _ _ Datatypes.S M) as M1;rewrite ready_rename in M1;
 apply all_intro,imp_intro;eapply node_property;[apply under;exact M1|unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;apply here]]. }
 pose proof (all_elim G _ t I) as J;rewrite property_inst in J;exact (use_at _ _ _ _ _ J B S).
Qed.
End ArithmeticParallelPassInduction.
Print Assumptions ArithmeticParallelPassInduction.total.

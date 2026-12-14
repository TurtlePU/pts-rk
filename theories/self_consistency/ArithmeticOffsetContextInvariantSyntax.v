(** One bounded invariant for cutoff, target code and original lookup map. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetContextParameters ArithmeticOffsetContextData.
Module ArithmeticOffsetContextInvariantSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters ArithmeticOffsetContextData.ArithmeticOffsetContextData.
Definition result P D n k E:=And (Le k n) (And (code P E) (And (mapped P D E k) (enclosed P D E))).
Definition point P I D n k E:=Imp (insertion I (Succ (context_bound P)) n D k E) (result P D n k E).
Definition at_code P I D:=alls 3 (context_bound P)
 (point (up_parameters 3 P) (up 3 I) (up 3 D) (Var 2) (Var 1) (Var 0)).
Definition property P I:=at_code (rename_parameters S P) (shift_term I) (Var 0).
Lemma result_bounded P D n k E : bounded (result P D n k E).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply code_bounded|apply bounded_and;[apply mapped_bounded|apply enclosed_bounded]]]. Qed.
Lemma point_bounded P I D n k E : bounded (point P I D n k E).
Proof. apply bounded_imp;[apply insertion_bounded|apply result_bounded]. Qed.
Lemma at_bounded P I D : bounded (at_code P I D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma result_rename P D n k E f : rename_formula f (result P D n k E)=result (rename_parameters f P) (rename_term f D) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold result;cbn [rename_formula];rewrite code_rename,mapped_rename,enclosed_rename;reflexivity. Qed.
Lemma point_rename P I D n k E f : rename_formula f (point P I D n k E)=point (rename_parameters f P) (rename_term f I) (rename_term f D) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite insertion_rename,result_rename;reflexivity. Qed.
Lemma at_rename P I D f : rename_formula f (at_code P I D)=at_code (rename_parameters f P) (rename_term f I) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma result_subst P D n k E f : subst_formula f (result P D n k E)=result (subst_parameters f P) (subst_term f D) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold result;cbn [subst_formula];rewrite code_subst,mapped_subst,enclosed_subst;reflexivity. Qed.
Lemma point_subst P I D n k E f : subst_formula f (point P I D n k E)=point (subst_parameters f P) (subst_term f I) (subst_term f D) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold point;cbn [subst_formula];rewrite insertion_subst,result_subst;reflexivity. Qed.
Lemma at_subst P I D f : subst_formula f (at_code P I D)=at_code (subst_parameters f P) (subst_term f I) (subst_term f D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P I D : inst D (property P I)=at_code P I D.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P I f : rename_formula (lift_rename f) (property P I)=property (rename_parameters f P) (rename_term f I).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P I : past (property P I)=before (property (rename_parameters S P) (shift_term I)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P I D n k E (H:derives G (at_code P I D))
 (HF:derives G (insertion I (Succ (context_bound P)) n D k E)) : derives G (result P D n k E).
Proof.
 pose (f:=fun j=>match j with 0=>E|1=>k|_=>n end).
 assert (HB:forall j,j<3->derives G (Le (f j) (context_bound P))).
 { intros [|[|[|j]]] Hj;try lia;unfold f;apply reflects;
   exact (ltac:(first [exact (field_bound G I (Succ (context_bound P)) Context [n;D;k;E] 3 HF)|
    exact (field_bound G I (Succ (context_bound P)) Context [n;D;k;E] 2 HF)|
    exact (field_bound G I (Succ (context_bound P)) Context [n;D;k;E] 0 HF)])). }
 pose proof (assigned 3 G (context_bound P) _ f HB H) as HH;rewrite point_subst,parameters_assign,!assign_up in HH.
 exact (imp_elim _ _ _ HH HF).
Defined.
Definition prior G P I D d n k E (HP:derives G (before (property P I) D))
 (HD:derives G (Le (Succ d) D)) (HF:derives G (insertion I (Succ (context_bound P)) n d k E)) :
 derives G (result P d n k E).
Proof. pose proof (use_row G _ D d HP HD) as H;rewrite property_inst in H;exact (use_at G P I d n k E H HF). Defined.
Definition result_D_equal G P D n k E x (HE:derives G (Eq D x)) (H:derives G (result P D n k E)) : derives G (result P x n k E).
Proof.
 pose proof (eq_subst G D x (result (rename_parameters S P) (Var 0) (shift_term n) (shift_term k) (shift_term E))) as K.
 unfold inst in K;rewrite !result_subst,!parameters_inst in K;cbn [subst_term replace_zero] in K;
 rewrite !instantiate_shift_term in K;exact (K HE H).
Defined.
Definition result_n_equal G P D n k E x (HE:derives G (Eq n x)) (H:derives G (result P D n k E)) : derives G (result P D x k E).
Proof.
 pose proof (eq_subst G n x (result (rename_parameters S P) (shift_term D) (Var 0) (shift_term k) (shift_term E))) as K.
 unfold inst in K;rewrite !result_subst,!parameters_inst in K;cbn [subst_term replace_zero] in K;
 rewrite !instantiate_shift_term in K;exact (K HE H).
Defined.
Definition result_k_equal G P D n k E x (HE:derives G (Eq k x)) (H:derives G (result P D n k E)) : derives G (result P D n x E).
Proof.
 pose proof (eq_subst G k x (result (rename_parameters S P) (shift_term D) (shift_term n) (Var 0) (shift_term E))) as K.
 unfold inst in K;rewrite !result_subst,!parameters_inst in K;cbn [subst_term replace_zero] in K;
 rewrite !instantiate_shift_term in K;exact (K HE H).
Defined.
Definition result_E_equal G P D n k E x (HE:derives G (Eq E x)) (H:derives G (result P D n k E)) : derives G (result P D n k x).
Proof.
 pose proof (eq_subst G E x (result (rename_parameters S P) (shift_term D) (shift_term n) (shift_term k) (Var 0))) as K.
 unfold inst in K;rewrite !result_subst,!parameters_inst in K;cbn [subst_term replace_zero] in K;
 rewrite !instantiate_shift_term in K;exact (K HE H).
Defined.
Definition result_equal G P D n k E D1 n1 k1 E1
 (HD:derives G (Eq D D1)) (HN:derives G (Eq n n1)) (HK:derives G (Eq k k1)) (HE:derives G (Eq E E1))
 (H:derives G (result P D n k E)) : derives G (result P D1 n1 k1 E1).
Proof. eapply result_E_equal;[exact HE|eapply result_k_equal;[exact HK|eapply result_n_equal;[exact HN|eapply result_D_equal;[exact HD|exact H]]]]. Defined.
End ArithmeticOffsetContextInvariantSyntax.
Print Assumptions ArithmeticOffsetContextInvariantSyntax.prior.

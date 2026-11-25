(** Counted head paths consume a literal readback certificate. The bounded
    induction retains an actual final certificate e with length+e <= d. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHeadPathProgram.
Module ArithmeticHeadPathReadbackSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition result N T n u j d v:=BEx d
 (And (Le (Add (shift_term j) (Var 0)) (shift_term d))
 (fact (shift_term T) (Succ (shift_term N)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [shift_term n;shift_term u;Var 0;shift_term v])).
Lemma result_bounded N T n u j d v : bounded (result N T n u j d v).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma result_rename N T n u j d v f : rename_formula f (result N T n u j d v)=
 result (rename_term f N) (rename_term f T) (rename_term f n) (rename_term f u)
 (rename_term f j) (rename_term f d) (rename_term f v).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite fact_rename;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma result_subst N T n u j d v f : subst_formula f (result N T n u j d v)=
 result (subst_term f N) (subst_term f T) (subst_term f n) (subst_term f u)
 (subst_term f j) (subst_term f d) (subst_term f v).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite fact_subst;
 cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G N T n u j d v e (HE:derives G (Le (Add j e) d))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;e;v])) :
 derives G (result N T n u j d v).
Proof.
 apply (ex_intro _ _ e);cbn [inst subst_formula subst_term replace_zero];rewrite fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact HE]|apply and_intro;assumption].
Defined.
Definition count_equal G N T n u i j d v (E:derives G (Eq i j))
 (HR:derives G (result N T n u i d v)) : derives G (result N T n u j d v).
Proof.
 pose proof (eq_subst G i j (result (shift_term N) (shift_term T) (shift_term n) (shift_term u) (Var 0) (shift_term d) (shift_term v))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D E HR).
Defined.
Definition identity G N T n t d v
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])) :
 derives G (result N T n t Zero d v).
Proof. eapply introduce;[eapply left_equality;[apply symmetry,left_zero|apply reflexive]|exact HR]. Defined.
Definition successor G N T n u j e d v (HE:derives G (Le (Succ e) d))
 (HR:derives G (result N T n u j e v)) : derives G (result N T n u (Succ j) d v).
Proof.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula rename_term] in PE.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply introduce;[|eapply and_right;eapply and_right;apply here].
 eapply left_equality;[apply symmetry,left_successor|].
 eapply transitive;[apply successor_monotone;eapply and_left;eapply and_right;apply here|apply under;exact PE].
Defined.
Definition point V H N T j n t u d v:=Imp (ArithmeticHeadPathProgram.fact V H n t j u)
 (Imp (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])
 (result N T n u j d v)).
Definition at_code V H N T j:=alls 5 (Add V N)
 (point (up 5 V) (up 5 H) (up 5 N) (up 5 T) (up 5 j) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property V H N T:=at_code (shift_term V) (shift_term H) (shift_term N) (shift_term T) (Var 0).
Lemma point_bounded V H N T j n t u d v : bounded (point V H N T j n t u d v).
Proof. apply bounded_imp;[apply ArithmeticHeadPathProgram.fact_bounded|apply bounded_imp;[apply fact_bounded|apply result_bounded]]. Qed.
Lemma at_bounded V H N T j : bounded (at_code V H N T j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V H N T j n t u d v f : rename_formula f (point V H N T j n t u d v)=
 point (rename_term f V) (rename_term f H) (rename_term f N) (rename_term f T) (rename_term f j)
 (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f d) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.fact_rename,fact_rename,result_rename;reflexivity. Qed.
Lemma point_subst V H N T j n t u d v f : subst_formula f (point V H N T j n t u d v)=
 point (subst_term f V) (subst_term f H) (subst_term f N) (subst_term f T) (subst_term f j)
 (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f d) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.fact_subst,fact_subst,result_subst;reflexivity. Qed.
Lemma at_rename V H N T j f : rename_formula f (at_code V H N T j)=
 at_code (rename_term f V) (rename_term f H) (rename_term f N) (rename_term f T) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V H N T j f : subst_formula f (at_code V H N T j)=
 at_code (subst_term f V) (subst_term f H) (subst_term f N) (subst_term f T) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V H N T j : inst j (property V H N T)=at_code V H N T j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V H N T f : rename_formula (lift_rename f) (property V H N T)=
 property (rename_term f V) (rename_term f H) (rename_term f N) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V H N T : past (property V H N T)=
 before (property (shift_term V) (shift_term H) (shift_term N) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V H N T j n t u d v (HP:derives G (at_code V H N T j))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])) :
 derives G (result N T n u j d v).
Proof.
 pose (a:=fun z=>match z with 0=>v|1=>d|2=>u|3=>t|_=>n end).
 assert (HB:forall z,z<5->derives G (Le (a z) (Add V N))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
   - eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v] 3 HR)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v] 2 HR)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 3 HF)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 1 HF)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 5 G (Add V N) _ a HB HP) as K;rewrite point_subst,!assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HF) HR).
Defined.
Definition prior_value G V H N T j i (HP:derives G (before (property V H N T) j))
 (HI:derives G (Le (Succ i) j)) : derives G (at_code V H N T i).
Proof. pose proof (use_row G _ j i HP HI) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticHeadPathReadbackSyntax.
Print Assumptions ArithmeticHeadPathReadbackSyntax.successor.
Print Assumptions ArithmeticHeadPathReadbackSyntax.use_at.

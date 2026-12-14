(** Bounded certificate-code induction for insertion of original weak
    targets and readbacks. The original certificate is unchanged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.
Module ArithmeticReadbackShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup.
Definition point q P d n k t v a b:=Imp (Le k n)
  (Imp (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v])
    (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a])
      (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b])
        (fact (out_aux P) (Succ (out_aux_bound P)) (slot (operation q)) [Succ n;a;d;b])))).
Definition one_at q P d:=alls 6 (shift_bound P)
  (point q (up_parameters 6 P) (up 6 d) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition joint P d:=And (one_at WeakRead P d) (And (one_at NormalRead P d) (one_at AtomicRead P d)).
Definition property P:=joint (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded q P d n k t v a b : bounded (point q P d n k t v a b).
Proof. unfold point;repeat first [apply bounded_imp|apply fact_bounded|constructor]. Qed.
Lemma one_bounded q P d : bounded (one_at q P d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded P d : bounded (joint P d).
Proof. apply bounded_and;[apply one_bounded|apply bounded_and;apply one_bounded]. Qed.
Lemma point_rename q P d n k t v a b f : rename_formula f (point q P d n k t v a b)=point q (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f v) (rename_term f a) (rename_term f b).
Proof. destruct P;unfold point,rename_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table shift_bound shift_table out_bound out_original out_aux_bound out_aux rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma one_rename q P d f : rename_formula f (one_at q P d)=one_at q (rename_parameters f P) (rename_term f d).
Proof. unfold one_at;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma joint_rename P d f : rename_formula f (joint P d)=joint (rename_parameters f P) (rename_term f d).
Proof. unfold joint;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma point_subst q P d n k t v a b f : subst_formula f (point q P d n k t v a b)=point q (subst_parameters f P) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f v) (subst_term f a) (subst_term f b).
Proof. destruct P;unfold point,subst_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table shift_bound shift_table out_bound out_original out_aux_bound out_aux subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma one_subst q P d f : subst_formula f (one_at q P d)=one_at q (subst_parameters f P) (subst_term f d).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma joint_subst P d f : subst_formula f (joint P d)=joint (subst_parameters f P) (subst_term f d).
Proof. unfold joint;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst P d : inst d (property P)=joint P d.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition choose G q P d (H:derives G (joint P d)) : derives G (one_at q P d).
Proof. destruct q;[exact (and_left _ _ _ H)|exact (and_left _ _ _ (and_right _ _ _ H))|exact (and_right _ _ _ (and_right _ _ _ H))]. Defined.
Definition use_one G q P d n k t v a b (HP:derives G (one_at q P d))
  (HC:derives G (Le (src_bound P) (shift_bound P))) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (operation q)) [Succ n;a;d;b]).
Proof.
  pose (f:=fun i=>match i with 0=>b|1=>a|2=>v|3=>t|4=>k|_=>n end).
  assert (HN:derives G (Le n (shift_bound P))).
  { eapply transitive;[apply reflects;exact (field_bound G _ _ (slot (operation q)) [n;t;d;v] 0 HF)|exact HC]. }
  assert (HS:forall i,i<6->derives G (Le (f i) (shift_bound P))).
  { intros [|[|[|[|[|[|i]]]]]] Hi;try lia;unfold f.
    - apply reflects;exact (field_bound G _ _ Shift [k;v;b] 2 HB).
    - apply reflects;exact (field_bound G _ _ Shift [k;t;a] 2 HA).
    - eapply transitive;[apply reflects;exact (field_bound G _ _ (slot (operation q)) [n;t;d;v] 3 HF)|exact HC].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ (slot (operation q)) [n;t;d;v] 1 HF)|exact HC].
    - eapply transitive;[exact HK|exact HN].
    - exact HN. }
  pose proof (assigned 6 G (shift_bound P) _ f HS HP) as HH;rewrite point_subst,parameters_assign,!assign_up in HH.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ HH HK) HF) HA) HB).
Defined.
Definition prior_one G q P d a (HP:derives G (before (property P) d)) (HA:derives G (Le (Succ a) d)) :
  derives G (one_at q P a).
Proof. pose proof (use_row G _ d a HP HA) as H;rewrite property_inst in H;exact (choose G q P a H). Defined.
End ArithmeticReadbackShiftSyntax.
Print Assumptions ArithmeticReadbackShiftSyntax.use_one.

(** Input-shift coherence as one bounded property of an original term code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticReplaceShiftSetup ArithmeticEnvironmentInsertionProgram.
Module ArithmeticReplaceShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup.
Definition replace P r n E t u:=fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;u].
Definition shifted P k t s:=fact (syntax_table P) (Succ (syntax_bound P)) Shift [k;t;s].
Definition inserted P k E F:=ArithmeticEnvironmentInsertionProgram.fact (insertion_table P) (Succ (insertion_bound P)) k E F.
Definition point P t r n E u k F s v:=Imp (replace P r n E t u)
  (Imp (shifted P k t s) (Imp (inserted P k E F) (Imp (replace P r n F s v) (Eq u v)))).
Definition at_code P t:=alls 8 (worker_bound P)
  (point (up_parameters 8 P) (up 8 t) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma replace_rename P r n E t u f : rename_formula f (replace P r n E t u)=
  replace (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold replace;rewrite fact_rename;reflexivity. Qed.
Lemma replace_subst P r n E t u s0 : subst_formula s0 (replace P r n E t u)=
  replace (subst_parameters s0 P) (subst_term s0 r) (subst_term s0 n) (subst_term s0 E) (subst_term s0 t) (subst_term s0 u).
Proof. unfold replace;rewrite fact_subst;reflexivity. Qed.
Lemma shifted_rename P k t s f : rename_formula f (shifted P k t s)=
  shifted (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f s).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k t s s0 : subst_formula s0 (shifted P k t s)=
  shifted (subst_parameters s0 P) (subst_term s0 k) (subst_term s0 t) (subst_term s0 s).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Lemma inserted_rename P k E F f : rename_formula f (inserted P k E F)=
  inserted (rename_parameters f P) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;reflexivity. Qed.
Lemma inserted_subst P k E F s0 : subst_formula s0 (inserted P k E F)=
  inserted (subst_parameters s0 P) (subst_term s0 k) (subst_term s0 E) (subst_term s0 F).
Proof. unfold inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_subst;reflexivity. Qed.
Lemma point_rename P t r n E u k F s v f : rename_formula f (point P t r n E u k F s v)=
  point (rename_parameters f P) (rename_term f t) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f k) (rename_term f F) (rename_term f s) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite replace_rename,shifted_rename,inserted_rename,replace_rename;reflexivity. Qed.
Lemma point_subst P t r n E u k F s v s0 : subst_formula s0 (point P t r n E u k F s v)=
  point (subst_parameters s0 P) (subst_term s0 t) (subst_term s0 r) (subst_term s0 n) (subst_term s0 E) (subst_term s0 u) (subst_term s0 k) (subst_term s0 F) (subst_term s0 s) (subst_term s0 v).
Proof. unfold point;cbn [subst_formula];rewrite replace_subst,shifted_subst,inserted_subst,replace_subst;reflexivity. Qed.
Lemma point_bounded P t r n E u k F s v : bounded (point P t r n E u k F s v).
Proof. unfold point;repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t s : subst_formula s (at_code P t)=at_code (subst_parameters s P) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition worker_field G P r n E t u j (H:derives G (replace P r n E t u)) :
  derives G (Le (nth j [r;n;E;t;u] Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;u] j H). Defined.
Definition shift_field G P k t s j (HM:derives G (conditions P)) (H:derives G (shifted P k t s)) :
  derives G (Le (nth j [k;t;s] Zero) (worker_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (syntax_table P) (Succ (syntax_bound P)) Shift [k;t;s] j H)|exact (syntax_in_worker G P HM)]. Defined.
Definition use_at G P t r n E u k F s v (HM:derives G (conditions P)) (HP:derives G (at_code P t))
  (HR:derives G (replace P r n E t u)) (HS:derives G (shifted P k t s))
  (HI:derives G (inserted P k E F)) (HT:derives G (replace P r n F s v)) : derives G (Eq u v).
Proof.
  pose (a:=fun z=>match z with 0=>v|1=>s|2=>F|3=>k|4=>u|5=>E|6=>n|_=>r end).
  assert (HA:forall z,z<8->derives G (Le (a z) (worker_bound P))).
  { intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try lia;unfold a.
    - exact (worker_field G P r n F s v 4 HT).
    - exact (shift_field G P k t s 2 HM HS).
    - exact (worker_field G P r n F s v 2 HT).
    - exact (shift_field G P k t s 0 HM HS).
    - exact (worker_field G P r n E t u 4 HR).
    - exact (worker_field G P r n E t u 2 HR).
    - exact (worker_field G P r n E t u 1 HR).
    - exact (worker_field G P r n E t u 0 HR). }
  pose proof (assigned 8 G (worker_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HR) HS) HI) HT).
Defined.
End ArithmeticReplaceShiftSyntax.
Print Assumptions ArithmeticReplaceShiftSyntax.use_at.

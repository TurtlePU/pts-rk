(** One bounded source-code induction for constructive substitution transport.
    All quantified inputs lie in the fixed insertion carrier Z. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticSubstitutionTransportSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point B R V U Z S W T t n j k u s v x h :=
  Imp (Le j k) (Imp (Le k n) (Imp (fact R (Succ B) Scope [Succ n;t])
    (Imp (fact U (Succ V) Scope [n;u]) (Imp (fact R (Succ B) Substitute [j;u;t;s])
      (Imp (fact S (Succ Z) Shift [k;u;v]) (Imp (fact S (Succ Z) Shift [k;s;x])
        (Imp (fact S (Succ Z) Shift [Succ k;t;h]) (fact T (Succ W) Substitute [j;v;h;x])))))))).
Definition at_code B R V U Z S W T t:=alls 8 Z
  (point (up 8 B) (up 8 R) (up 8 V) (up 8 U) (up 8 Z) (up 8 S) (up 8 W) (up 8 T)
    (up 8 t) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property B R V U Z S W T:=at_code (shift_term B) (shift_term R) (shift_term V) (shift_term U)
  (shift_term Z) (shift_term S) (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded B R V U Z S W T t n j k u s v x h : bounded (point B R V U Z S W T t n j k u s v x h).
Proof. unfold point;repeat first [apply bounded_imp|apply fact_bounded|constructor]. Qed.
Lemma at_bounded B R V U Z S W T t : bounded (at_code B R V U Z S W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R V U Z S W T t n j k u s v x h f : rename_formula f (point B R V U Z S W T t n j k u s v x h)=point (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f U) (rename_term f Z) (rename_term f S) (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f n) (rename_term f j) (rename_term f k) (rename_term f u) (rename_term f s) (rename_term f v) (rename_term f x) (rename_term f h).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst B R V U Z S W T t n j k u s v x h f : subst_formula f (point B R V U Z S W T t n j k u s v x h)=point (subst_term f B) (subst_term f R) (subst_term f V) (subst_term f U) (subst_term f Z) (subst_term f S) (subst_term f W) (subst_term f T) (subst_term f t) (subst_term f n) (subst_term f j) (subst_term f k) (subst_term f u) (subst_term f s) (subst_term f v) (subst_term f x) (subst_term f h).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename B R V U Z S W T t f : rename_formula f (at_code B R V U Z S W T t)=at_code (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f U) (rename_term f Z) (rename_term f S) (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst B R V U Z S W T t f : subst_formula f (at_code B R V U Z S W T t)=at_code (subst_term f B) (subst_term f R) (subst_term f V) (subst_term f U) (subst_term f Z) (subst_term f S) (subst_term f W) (subst_term f T) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R V U Z S W T t : inst t (property B R V U Z S W T)=at_code B R V U Z S W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R V U Z S W T f : rename_formula (lift_rename f) (property B R V U Z S W T)=
  property (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f U)
    (rename_term f Z) (rename_term f S) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R V U Z S W T : past (property B R V U Z S W T)=
  before (property (shift_term B) (shift_term R) (shift_term V) (shift_term U)
    (shift_term Z) (shift_term S) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R V U Z S W T t n j k u s v x h
  (HP:derives G (at_code B R V U Z S W T t)) (CB:derives G (Le B Z))
  (HJ:derives G (Le j k)) (HK:derives G (Le k n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t])) (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HO:derives G (fact R (Succ B) Substitute [j;u;t;s])) (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HX:derives G (fact S (Succ Z) Shift [k;s;x])) (HH:derives G (fact S (Succ Z) Shift [Succ k;t;h])) :
  derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose (f:=fun z=>match z with 0=>h|1=>x|2=>v|3=>s|4=>u|5=>k|6=>j|_=>n end).
  assert (HN:derives G (Le n Z)).
  { eapply transitive;[|exact CB]. apply forget_successor,reflects.
    exact (field_bound G R (Succ B) Scope [Succ n;t] 0 HS). }
  assert (HB:forall z,z<8->derives G (Le (f z) Z)).
  { intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try lia;unfold f.
    - apply reflects;exact (field_bound G S (Succ Z) Shift [Succ k;t;h] 2 HH).
    - apply reflects;exact (field_bound G S (Succ Z) Shift [k;s;x] 2 HX).
    - apply reflects;exact (field_bound G S (Succ Z) Shift [k;u;v] 2 HV).
    - eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Substitute [j;u;t;s] 3 HO)|exact CB].
    - eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Substitute [j;u;t;s] 1 HO)|exact CB].
    - eapply transitive;[exact HK|exact HN].
    - eapply transitive;[exact HJ|eapply transitive;[exact HK|exact HN]].
    - exact HN. }
  pose proof (assigned 8 G Z _ f HB HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _
    (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HJ) HK) HS) HU) HO) HV) HX) HH).
Defined.
Definition prior_value G B R V U Z S W T t a (HP:derives G (before (property B R V U Z S W T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code B R V U Z S W T a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticSubstitutionTransportSyntax.
Print Assumptions ArithmeticSubstitutionTransportSyntax.use_at.

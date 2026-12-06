(** One bounded two-query invariant schema for source- or certificate-code
    induction. It covers either result agreement or incompatibility; operation
    tags and the conclusion are fixed proof metadata, never semantic premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram.
Module ArithmeticQueryPairSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Inductive focus:=
| Source
| Certificate.
Inductive conclusion:=
| Agreement
| Exclusion.
Definition result c u v:=match c with Agreement=>Eq u v|Exclusion=>Bot end.
Definition input f (a b:term):=match f with Source=>a|Certificate=>b end.
Definition script f (a b:term):=match f with Source=>b|Certificate=>a end.
Definition point lo ro c T n k x d e u v:=Imp (fact T n (slot lo) [k;x;d;u])
  (Imp (fact T n (slot ro) [k;x;e;v]) (result c u v)).
Definition at_code f lo ro c V T n a:=alls 5 V
  (point lo ro c (up 5 T) (up 5 n) (Var 4) (input f (up 5 a) (Var 3)) (script f (up 5 a) (Var 3))
    (Var 2) (Var 1) (Var 0)).
Definition property f lo ro c V T n:=at_code f lo ro c (shift_term V) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded lo ro c T n k x d e u v : bounded (point lo ro c T n k x d e u v).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|destruct c;constructor]]. Qed.
Lemma at_bounded f lo ro c V T n a : bounded (at_code f lo ro c V T n a).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename lo ro c T n k x d e u v h : rename_formula h (point lo ro c T n k x d e u v)=
  point lo ro c (rename_term h T) (rename_term h n) (rename_term h k) (rename_term h x)
    (rename_term h d) (rename_term h e) (rename_term h u) (rename_term h v).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;destruct c;reflexivity. Qed.
Lemma point_subst lo ro c T n k x d e u v s : subst_formula s (point lo ro c T n k x d e u v)=
  point lo ro c (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s x)
    (subst_term s d) (subst_term s e) (subst_term s u) (subst_term s v).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;destruct c;reflexivity. Qed.
Lemma at_rename f lo ro c V T n a h : rename_formula h (at_code f lo ro c V T n a)=
  at_code f lo ro c (rename_term h V) (rename_term h T) (rename_term h n) (rename_term h a).
Proof. destruct f;unfold at_code;cbn [input script];rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst f lo ro c V T n a s : subst_formula s (at_code f lo ro c V T n a)=
  at_code f lo ro c (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s a).
Proof. destruct f;unfold at_code;cbn [input script];rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst f lo ro c V T n a : inst a (property f lo ro c V T n)=at_code f lo ro c V T n a.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename f lo ro c V T n h : rename_formula (lift_rename h) (property f lo ro c V T n)=
  property f lo ro c (rename_term h V) (rename_term h T) (rename_term h n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property f lo ro c V T n : past (property f lo ro c V T n)=
  before (property f lo ro c (shift_term V) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G f lo ro c V T a b k e u v (HU:derives G (at_code f lo ro c V T (Succ V) a))
  (HF:derives G (fact T (Succ V) (slot lo) [k;input f a b;script f a b;u]))
  (HK:derives G (fact T (Succ V) (slot ro) [k;input f a b;e;v])) : derives G (result c u v).
Proof.
  pose (s:=fun i=>match i with 0=>v|1=>u|2=>e|3=>b|_=>k end).
  assert (HB:forall i,i<5->derives G (Le (s i) V)).
  { intros [|[|[|[|[|i]]]]] Hi;try lia;unfold s.
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot ro) [k;input f a b;e;v] 3 HK)).
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot lo) [k;input f a b;script f a b;u] 3 HF)).
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot ro) [k;input f a b;e;v] 2 HK)).
    - destruct f.
      + exact (reflects G _ _ (field_bound G T (Succ V) (slot lo) [k;a;b;u] 2 HF)).
      + exact (reflects G _ _ (field_bound G T (Succ V) (slot lo) [k;b;a;u] 1 HF)).
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot lo) [k;input f a b;script f a b;u] 0 HF)). }
  pose proof (assigned 5 G V _ s HB HU) as H.
  destruct f;cbn [input script] in *;rewrite point_subst,!assign_up in H;
    exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HK).
Defined.
Definition prior_value G f lo ro c V T n x a (HP:derives G (before (property f lo ro c V T n) x))
  (HA:derives G (Le (Succ a) x)) : derives G (at_code f lo ro c V T n a).
Proof. pose proof (use_row G _ x a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticQueryPairSyntax.
Print Assumptions ArithmeticQueryPairSyntax.use_at.
Print Assumptions ArithmeticQueryPairSyntax.prior_value.

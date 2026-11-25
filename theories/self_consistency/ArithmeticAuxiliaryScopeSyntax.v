(** One bounded source-code induction schema for normal, atomic and typed
    subjects. Only the newly constructed original Scope head is bounded. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.
Module ArithmeticAuxiliaryScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Inductive kind:=
| NormalSubject
| AtomicSubject
| TypedSubject.
Definition operation q:=match q with NormalSubject=>Normal|AtomicSubject=>AtomicNormal|TypedSubject=>Typing end.
Definition arguments q (n D t A:term):=match q with TypedSubject=>[n;D;t;A]|_=>[n;t] end.
Definition shape (normal:bool):=if normal then NormalSubject else AtomicSubject.
Lemma shape_operation normal : operation (shape normal)=normal_op normal.
Proof. destruct normal;reflexivity. Qed.
Lemma shape_arguments normal n D t A : arguments (shape normal) n D t A=[n;t].
Proof. destruct normal;reflexivity. Qed.
Definition point q V W T U n D t A:=Imp (fact T (Succ V) (slot (operation q)) (arguments q n D t A))
  (Imp (Le (invoke Scope [n;t]) W) (fact U (Succ W) Scope [n;t])).
Definition at_code q V W T U t:=alls 3 V (point q (up 3 V) (up 3 W) (up 3 T) (up 3 U) (Var 2) (Var 1) (up 3 t) (Var 0)).
Definition joint V W T U t:=And (at_code NormalSubject V W T U t)
  (And (at_code AtomicSubject V W T U t) (at_code TypedSubject V W T U t)).
Definition property V W T U:=joint (shift_term V) (shift_term W) (shift_term T) (shift_term U) (Var 0).
Lemma point_bounded q V W T U n D t A : bounded (point q V W T U n D t A).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma at_bounded q V W T U t : bounded (at_code q V W T U t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded V W T U t : bounded (joint V W T U t).
Proof. apply bounded_and;[apply at_bounded|apply bounded_and;apply at_bounded]. Qed.
Lemma point_rename q V W T U n D t A f : rename_formula f (point q V W T U n D t A)=
  point q (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U)
    (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;destruct q;reflexivity. Qed.
Lemma point_subst q V W T U n D t A s : subst_formula s (point q V W T U n D t A)=
  point q (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U)
    (subst_term s n) (subst_term s D) (subst_term s t) (subst_term s A).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;destruct q;reflexivity. Qed.
Lemma at_rename q V W T U t f : rename_formula f (at_code q V W T U t)=
  at_code q (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst q V W T U t s : subst_formula s (at_code q V W T U t)=
  at_code q (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma joint_rename V W T U t f : rename_formula f (joint V W T U t)=
  joint (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f t).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst V W T U t s : subst_formula s (joint V W T U t)=
  joint (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst V W T U t : inst t (property V W T U)=joint V W T U t.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W T U f : rename_formula (lift_rename f) (property V W T U)=
  property (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V W T U : past (property V W T U)=
  before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G q V W T U t n D A (HP:derives G (at_code q V W T U t))
  (HF:derives G (fact T (Succ V) (slot (operation q)) (arguments q n D t A)))
  (HB:derives G (Le (invoke Scope [n;t]) W)) : derives G (fact U (Succ W) Scope [n;t]).
Proof.
  pose (a:=fun j=>match j with 0=>match q with TypedSubject=>A|_=>Zero end|
    1=>match q with TypedSubject=>D|_=>Zero end|_=>n end).
  assert (HA:forall j,j<3->derives G (Le (a j) V)).
  { intros [|[|[|j]]] Hj;try lia;unfold a;destruct q;try apply zero;apply reflects;
      first [exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 3 HF)
      |exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 1 HF)
      |exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 0 HF)
      |exact (field_bound G T (Succ V) (slot Normal) [n;t] 0 HF)
      |exact (field_bound G T (Succ V) (slot AtomicNormal) [n;t] 0 HF)]. }
  pose proof (assigned 3 G V _ a HA HP) as H;rewrite point_subst,!assign_up in H.
  destruct q;exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_value G q V W T U t a (HP:derives G (before (property V W T U) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code q V W T U a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;
  destruct q;[exact (and_left _ _ _ H)|exact (and_left _ _ _ (and_right _ _ _ H))|exact (and_right _ _ _ (and_right _ _ _ H))]. Defined.
End ArithmeticAuxiliaryScopeSyntax.
Print Assumptions ArithmeticAuxiliaryScopeSyntax.use_at.
Print Assumptions ArithmeticAuxiliaryScopeSyntax.prior_value.

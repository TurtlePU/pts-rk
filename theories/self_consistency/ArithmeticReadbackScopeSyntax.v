(** Joint original input/output scope for weak targets and both readback
    forms. The induction index is the literal certificate code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
  ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax.
Module ArithmeticReadbackScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Inductive kind:=WeakRead|NormalRead|AtomicRead.
Definition operation q:=match q with WeakRead=>WeakTarget|NormalRead=>ReadN|AtomicRead=>ReadA end.
Definition read_kind (normal:bool):=if normal then NormalRead else AtomicRead.
Lemma read_operation normal : operation (read_kind normal)=ArithmeticReadbackFunctionSyntax.op normal.
Proof. destruct normal;reflexivity. Qed.
Definition endpoint (out:bool) (t v:term):=if out then v else t.
Lemma endpoint_rename out t v f : rename_term f (endpoint out t v)=endpoint out (rename_term f t) (rename_term f v).
Proof. destruct out;reflexivity. Qed.
Lemma endpoint_subst out t v f : subst_term f (endpoint out t v)=endpoint out (subst_term f t) (subst_term f v).
Proof. destruct out;reflexivity. Qed.
Definition point q out V W T U k t d v:=Imp (fact T (Succ V) (slot (operation q)) [k;t;d;v])
  (Imp (Le (invoke Scope [k;endpoint out t v]) W) (fact U (Succ W) Scope [k;endpoint out t v])).
Definition one_at q out V W T U d:=alls 3 V
  (point q out (up 3 V) (up 3 W) (up 3 T) (up 3 U) (Var 2) (Var 1) (up 3 d) (Var 0)).
Definition sides q V W T U d:=And (one_at q false V W T U d) (one_at q true V W T U d).
Definition joint V W T U d:=And (sides WeakRead V W T U d) (And (sides NormalRead V W T U d) (sides AtomicRead V W T U d)).
Definition property V W T U:=joint (shift_term V) (shift_term W) (shift_term T) (shift_term U) (Var 0).
Lemma point_bounded q out V W T U k t d v : bounded (point q out V W T U k t d v).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma one_bounded q out V W T U d : bounded (one_at q out V W T U d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma sides_bounded q V W T U d : bounded (sides q V W T U d).
Proof. apply bounded_and;apply one_bounded. Qed.
Lemma joint_bounded V W T U d : bounded (joint V W T U d).
Proof. apply bounded_and;[apply sides_bounded|apply bounded_and;apply sides_bounded]. Qed.
Lemma point_rename q out V W T U k t d v f : rename_formula f (point q out V W T U k t d v)=point q out (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;destruct out;reflexivity. Qed.
Lemma one_rename q out V W T U d f : rename_formula f (one_at q out V W T U d)=one_at q out (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f d).
Proof. unfold one_at;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma sides_rename q V W T U d f : rename_formula f (sides q V W T U d)=sides q (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f d).
Proof. unfold sides;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma joint_rename V W T U d f : rename_formula f (joint V W T U d)=joint (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f d).
Proof. unfold joint;cbn [rename_formula];rewrite !sides_rename;reflexivity. Qed.
Lemma point_subst q out V W T U k t d v f : subst_formula f (point q out V W T U k t d v)=point q out (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f U) (subst_term f k) (subst_term f t) (subst_term f d) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;destruct out;reflexivity. Qed.
Lemma one_subst q out V W T U d f : subst_formula f (one_at q out V W T U d)=one_at q out (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f U) (subst_term f d).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma sides_subst q V W T U d f : subst_formula f (sides q V W T U d)=sides q (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f U) (subst_term f d).
Proof. unfold sides;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma joint_subst V W T U d f : subst_formula f (joint V W T U d)=joint (subst_term f V) (subst_term f W) (subst_term f T) (subst_term f U) (subst_term f d).
Proof. unfold joint;cbn [subst_formula];rewrite !sides_subst;reflexivity. Qed.
Lemma property_inst V W T U d : inst d (property V W T U)=joint V W T U d.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W T U f : rename_formula (lift_rename f) (property V W T U)=
  property (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V W T U : past (property V W T U)=before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition choose G q out V W T U d (H:derives G (joint V W T U d)) : derives G (one_at q out V W T U d).
Proof.
  assert (HS:derives G (sides q V W T U d)).
  { destruct q;[exact (and_left _ _ _ H)|exact (and_left _ _ _ (and_right _ _ _ H))|exact (and_right _ _ _ (and_right _ _ _ H))]. }
  destruct out;[eapply and_right|eapply and_left];exact HS.
Defined.
Definition use_one G q out V W T U k t d v (HP:derives G (one_at q out V W T U d))
  (HF:derives G (fact T (Succ V) (slot (operation q)) [k;t;d;v]))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  derives G (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose (s:=fun i=>match i with 0=>v|1=>t|_=>k end).
  assert (HS:forall i,i<3->derives G (Le (s i) V)).
  { intros [|[|[|i]]] Hi;try lia;unfold s;apply reflects;
      first [exact (field_bound G T (Succ V) (slot (operation q)) [k;t;d;v] 3 HF)|
        exact (field_bound G T (Succ V) (slot (operation q)) [k;t;d;v] 1 HF)|
        exact (field_bound G T (Succ V) (slot (operation q)) [k;t;d;v] 0 HF)]. }
  pose proof (assigned 3 G V _ s HS HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_one G q out V W T U d a (HP:derives G (before (property V W T U) d))
  (HA:derives G (Le (Succ a) d)) : derives G (one_at q out V W T U a).
Proof. pose proof (use_row G _ d a HP HA) as H;rewrite property_inst in H;exact (choose G q out V W T U a H). Defined.
End ArithmeticReadbackScopeSyntax.
Print Assumptions ArithmeticReadbackScopeSyntax.use_one.
Print Assumptions ArithmeticReadbackScopeSyntax.prior_one.

(** A separate least finite insertion relation. Only insertion at cutoff zero
    requires a well-formed target extension. Lifting requires the actual Shift
    of the declaration and does not assume the lifted context is well formed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticContextInsertionBounds ArithmeticCallSyntax.
Module ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds.
Lemma binary_subst tag a b f : subst_term f (binary tag a b)=binary tag (subst_term f a) (subst_term f b).
Proof. unfold binary,unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.

Definition insertion I r n D k E:=fact I r Context [n;D;k;E].
Definition base_point T n q i D A:=And (Eq (query i D Zero (binary GExtend D A)) q)
  (fact T n (slot Wf) [Succ i;binary GExtend D A]).
Definition lift_point S m I r q i D k E A B:=
  And (Eq (query (Succ i) (binary GExtend D A) (Succ k) (binary GExtend E B)) q)
    (And (insertion I r i D k E) (fact S m Shift [k;A;B])).
Definition base_operator V T n:=witnesses 3 V
  (Guard (base_point (up 3 T) (up 3 n) (Var 3) (Var 0) (Var 1) (Var 2))).
Definition lift_operator V S m:=witnesses 6 V
  (Both (Guard (Eq (query (Succ (Var 0)) (binary GExtend (Var 1) (Var 4))
    (Succ (Var 2)) (binary GExtend (Var 3) (Var 5))) (Var 6)))
    (Both (Reference (query (Var 0) (Var 1) (Var 2) (Var 3)))
      (Guard (fact (up 6 S) (up 6 m) Shift [Var 2;Var 4;Var 5])))).
Definition operator V S m T n:=Either (base_operator V T n) (lift_operator V S m).
Definition model V S m T n I r:=
  least (operator (shift_term V) (shift_term S) (shift_term m) (shift_term T) (shift_term n)) I r.
Definition base_at V T n q:=exists_block 3 V
  (base_point (up 3 T) (up 3 n) (up 3 q) (Var 0) (Var 1) (Var 2)).
Definition lift_at V S m I r q:=exists_block 6 V
  (lift_point (up 6 S) (up 6 m) (up 6 I) (up 6 r) (up 6 q)
    (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)).
Lemma insertion_bounded I r i D k E : bounded (insertion I r i D k E).
Proof. apply fact_bounded. Qed.
Lemma base_point_bounded T n q i D A : bounded (base_point T n q i D A).
Proof. apply bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma lift_point_bounded S m I r q i D k E A B : bounded (lift_point S m I r q i D k E A B).
Proof. apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma operator_bounded V S m T n : bounded_expression (operator V S m T n).
Proof.
  apply bounded_either.
  - apply witnesses_bounded,bounded_guard,base_point_bounded.
  - apply witnesses_bounded,bounded_both;[apply bounded_guard;constructor|].
    apply bounded_both;[apply bounded_reference|apply bounded_guard,fact_bounded].
Qed.
Lemma insertion_rename I r i D k E f : rename_formula f (insertion I r i D k E)=
  insertion (rename_term f I) (rename_term f r) (rename_term f i) (rename_term f D) (rename_term f k) (rename_term f E).
Proof. unfold insertion;rewrite fact_rename;reflexivity. Qed.
Lemma insertion_subst I r i D k E f : subst_formula f (insertion I r i D k E)=
  insertion (subst_term f I) (subst_term f r) (subst_term f i) (subst_term f D) (subst_term f k) (subst_term f E).
Proof. unfold insertion;rewrite fact_subst;reflexivity. Qed.
Lemma base_point_rename T n q i D A f : rename_formula f (base_point T n q i D A)=
  base_point (rename_term f T) (rename_term f n) (rename_term f q) (rename_term f i) (rename_term f D) (rename_term f A).
Proof. unfold base_point;cbn [rename_formula];rewrite query_rename,fact_rename;cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Lemma base_point_subst T n q i D A f : subst_formula f (base_point T n q i D A)=
  base_point (subst_term f T) (subst_term f n) (subst_term f q) (subst_term f i) (subst_term f D) (subst_term f A).
Proof. unfold base_point;cbn [subst_formula];rewrite query_subst,fact_subst;cbn [map subst_term];rewrite !binary_subst;reflexivity. Qed.
Lemma lift_point_rename S m I r q i D k E A B f : rename_formula f (lift_point S m I r q i D k E A B)=
  lift_point (rename_term f S) (rename_term f m) (rename_term f I) (rename_term f r) (rename_term f q)
    (rename_term f i) (rename_term f D) (rename_term f k) (rename_term f E) (rename_term f A) (rename_term f B).
Proof. unfold lift_point;cbn [rename_formula];rewrite query_rename,insertion_rename,fact_rename;cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Lemma lift_point_subst S m I r q i D k E A B f : subst_formula f (lift_point S m I r q i D k E A B)=
  lift_point (subst_term f S) (subst_term f m) (subst_term f I) (subst_term f r) (subst_term f q)
    (subst_term f i) (subst_term f D) (subst_term f k) (subst_term f E) (subst_term f A) (subst_term f B).
Proof. unfold lift_point;cbn [subst_formula];rewrite query_subst,insertion_subst,fact_subst;cbn [map subst_term];rewrite !binary_subst;reflexivity. Qed.
Lemma base_operator_rename V T n f : rename (lift_rename f) (base_operator (shift_term V) (shift_term T) (shift_term n))=
  base_operator (shift_term (rename_term f V)) (shift_term (rename_term f T)) (shift_term (rename_term f n)).
Proof.
  unfold base_operator;rewrite witnesses_rename;cbn [rename];rewrite base_point_rename,!up_rename,!rename_shift.
  cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma lift_operator_rename V S m f : rename (lift_rename f) (lift_operator (shift_term V) (shift_term S) (shift_term m))=
  lift_operator (shift_term (rename_term f V)) (shift_term (rename_term f S)) (shift_term (rename_term f m)).
Proof.
  unfold lift_operator;rewrite witnesses_rename;cbn [rename rename_formula];rewrite !query_rename,fact_rename,!up_rename,!rename_shift.
  cbn [map rename_term lift_many lift_rename];rewrite !binary_rename;reflexivity.
Qed.
Lemma operator_rename V S m T n f : rename (lift_rename f) (operator (shift_term V) (shift_term S) (shift_term m) (shift_term T) (shift_term n))=
  operator (shift_term (rename_term f V)) (shift_term (rename_term f S)) (shift_term (rename_term f m)) (shift_term (rename_term f T)) (shift_term (rename_term f n)).
Proof. unfold operator;cbn [rename];rewrite base_operator_rename,lift_operator_rename;reflexivity. Qed.
Lemma model_rename V S m T n I r f : rename_formula f (model V S m T n I r)=
  model (rename_term f V) (rename_term f S) (rename_term f m) (rename_term f T) (rename_term f n) (rename_term f I) (rename_term f r).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma base_exact V T n I r q : inst q (formula_of (base_operator (shift_term V) (shift_term T) (shift_term n)) (shift_term I) (shift_term r))=
  base_at V T n q.
Proof.
  unfold base_operator,inst;rewrite witnesses_formula,block_subst,instantiate_shift_term.
  cbn [formula_of];rewrite base_point_subst,!lifted_up,!instantiate_shift_term.
  cbn [subst_term lifts lift_subst replace_zero];unfold base_at,shift_term,up;rewrite !rename_term_comp;reflexivity.
Qed.
Lemma lift_exact V S m I r q : inst q (formula_of (lift_operator (shift_term V) (shift_term S) (shift_term m)) (shift_term I) (shift_term r))=
  lift_at V S m I r q.
Proof.
  unfold lift_operator,inst;rewrite witnesses_formula,block_subst,instantiate_shift_term.
  change (exists_block 6 V (subst_formula (lifts 6 (replace_zero q))
    (lift_point (up 6 (shift_term S)) (up 6 (shift_term m)) (up 6 (shift_term I)) (up 6 (shift_term r))
      (Var 6) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)))=lift_at V S m I r q).
  rewrite lift_point_subst,!lifted_up,!instantiate_shift_term.
  cbn [subst_term lifts lift_subst replace_zero];unfold lift_at,shift_term,up;rewrite !rename_term_comp;reflexivity.
Qed.
Definition exists_model G V S m T n r : derives G (BEx (capacity r)
  (model (shift_term V) (shift_term S) (shift_term m) (shift_term T) (shift_term n) (Var 0) (shift_term r))).
Proof.
  pose proof (construct_least G (operator (shift_term V) (shift_term S) (shift_term m) (shift_term T) (shift_term n)) r
    (operator_bounded _ _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticContextInsertionSyntax.
Print Assumptions ArithmeticContextInsertionSyntax.operator_bounded.
Print Assumptions ArithmeticContextInsertionSyntax.exists_model.

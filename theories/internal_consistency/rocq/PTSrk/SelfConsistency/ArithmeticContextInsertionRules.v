(** Literal introduction and inversion for the bounded context-insertion
    relation. The extension rule assumes Shift, never the desired target Wf. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.
From PTSrk.SelfConsistency Require Import ArithmeticLocalAssignments ArithmeticBoundedBlockSubstitution ArithmeticQuantifierBlocks
  ArithmeticHornClosureLaws ArithmeticFiniteRelationConsequences ArithmeticContextInsertionSyntax.
Module ArithmeticContextInsertionRules.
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
Import ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticHornClosureLaws.ArithmeticHornClosureLaws
  ArithmeticContextInsertionSyntax.ArithmeticContextInsertionSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Lemma operator_exact V S m T n I r q :
  inst q (formula_of (operator (shift_term V) (shift_term S) (shift_term m) (shift_term T) (shift_term n)) (shift_term I) (shift_term r))=
  Or (base_at V T n q) (lift_at V S m I r q).
Proof.
  change (Or (inst q (formula_of (base_operator (shift_term V) (shift_term T) (shift_term n)) (shift_term I) (shift_term r)))
    (inst q (formula_of (lift_operator (shift_term V) (shift_term S) (shift_term m)) (shift_term I) (shift_term r)))=
    Or (base_at V T n q) (lift_at V S m I r q)).
  rewrite base_exact,lift_exact;reflexivity.
Qed.
Definition introduce G V S m T n I r i D k E (HM:derives G (model V S m T n I r))
  (HB:derives G (Le (Succ (query i D k E)) r))
  (HC:derives G (Or (base_at V T n (query i D k E)) (lift_at V S m I r (query i D k E)))) :
  derives G (insertion I r i D k E).
Proof.
  apply and_intro;[exact HB|].
  eapply imp_elim;[eapply use_closed;[apply least_closed;exact HM|exact HB]|].
  rewrite <-instance_formula,operator_exact;exact HC.
Defined.
Definition base G V S m T n I r i D A
  (HM:derives G (model V S m T n I r))
  (Hi:derives G (Le i V)) (HD:derives G (Le D V)) (HA:derives G (Le A V))
  (HW:derives G (fact T n (slot Wf) [Succ i;binary GExtend D A]))
  (HB:derives G (Le (Succ (query i D Zero (binary GExtend D A))) r)) :
  derives G (insertion I r i D Zero (binary GExtend D A)).
Proof.
  eapply introduce;[exact HM|exact HB|apply or_left].
  pose (f:=fun j=>match j with 0=>i|1=>D|_=>A end).
  unfold base_at;rewrite <-(tail_formula 3 f (exists_block 3 V
    (base_point (up 3 T) (up 3 n) (up 3 (query i D Zero (binary GExtend D A))) (Var 0) (Var 1) (Var 2)))).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros [|[|[|j]]] Hj;try lia;rewrite tail_term,assign_before by lia;exact (ltac:(first [exact Hi|exact HD|exact HA])).
  - rewrite base_point_subst,!assign_up;cbn [subst_term assign extend f].
    apply and_intro;[apply eq_reflexivity|exact HW].
Defined.
Definition lift G V S m T n I r i D k E A B
  (HM:derives G (model V S m T n I r))
  (Hi:derives G (Le i V)) (HD:derives G (Le D V)) (HK:derives G (Le k V))
  (HE:derives G (Le E V)) (HA:derives G (Le A V)) (HB:derives G (Le B V))
  (HP:derives G (insertion I r i D k E)) (HS:derives G (fact S m Shift [k;A;B]))
  (HQ:derives G (Le (Succ (query (Succ i) (binary GExtend D A) (Succ k) (binary GExtend E B))) r)) :
  derives G (insertion I r (Succ i) (binary GExtend D A) (Succ k) (binary GExtend E B)).
Proof.
  eapply introduce;[exact HM|exact HQ|apply or_right].
  pose (f:=fun j=>match j with 0=>i|1=>D|2=>k|3=>E|4=>A|_=>B end).
  unfold lift_at;rewrite <-(tail_formula 6 f (exists_block 6 V
    (lift_point (up 6 S) (up 6 m) (up 6 I) (up 6 r)
      (up 6 (query (Succ i) (binary GExtend D A) (Succ k) (binary GExtend E B)))
      (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)))).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros [|[|[|[|[|[|j]]]]]] Hj;try lia;rewrite tail_term,assign_before by lia;
      exact (ltac:(first [exact Hi|exact HD|exact HK|exact HE|exact HA|exact HB])).
  - rewrite lift_point_subst,!assign_up;cbn [subst_term assign extend f].
    apply and_intro;[apply eq_reflexivity|apply and_intro;assumption].
Defined.
Definition invert G V S m T n I r i D k E (HM:derives G (model V S m T n I r))
  (HF:derives G (insertion I r i D k E)) :
  derives G (Or (base_at V T n (query i D k E)) (lift_at V S m I r (query i D k E))).
Proof.
  rewrite <-operator_exact,instance_formula.
  eapply ArithmeticFiniteRelationConsequences.invert;[apply operator_bounded|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition cases G V S m T n I r i D k E Q (HM:derives G (model V S m T n I r))
  (HF:derives G (insertion I r i D k E))
  (HB:derives (base_point (up 3 T) (up 3 n) (up 3 (query i D k E)) (Var 0) (Var 1) (Var 2)::context 3 V G) (raise 3 Q))
  (HL:derives (lift_point (up 6 S) (up 6 m) (up 6 I) (up 6 r) (up 6 (query i D k E))
    (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)::context 6 V G) (raise 6 Q)) :
  derives G Q.
Proof.
  eapply or_elim;[exact (invert G V S m T n I r i D k E HM HF)| |].
  - eapply eliminate;[|apply here].
    eapply weaken;[|exact HB];intros X [<-|HX];[left;reflexivity|right].
    eapply context_inclusion;[|exact HX];intros Y HY;right;exact HY.
  - eapply eliminate;[|apply here].
    eapply weaken;[|exact HL];intros X [<-|HX];[left;reflexivity|right].
    eapply context_inclusion;[|exact HX];intros Y HY;right;exact HY.
Defined.
End ArithmeticContextInsertionRules.
Print Assumptions ArithmeticContextInsertionRules.base.
Print Assumptions ArithmeticContextInsertionRules.lift.
Print Assumptions ArithmeticContextInsertionRules.cases.

(** Construct bounded Shift certificates for the original sort and variable
    leaves. Successor numeral codes are produced inside EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticFormulaActions
  ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticPairDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticArgumentPruning
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeConstructors ArithmeticShiftConstructors ArithmeticNaturalTotality
  ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftConstructionCarrier.
Module ArithmeticShiftTotalityLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes
  ArithmeticShiftOutputSyntax.ArithmeticShiftOutputSyntax ArithmeticShiftConstructionCarrier.ArithmeticShiftConstructionCarrier.
Definition copy G variable B S W T n k a i (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n))
  (HN:derives G (fact S (Succ B) Natural [a;i]))
  (HF:derives G (fact S (Succ B) Scope [n;unary (leaf_tag variable) a]))
  (HL:derives G (if variable then Le (Succ i) k else Eq Zero Zero)) :
  derives G (certificate W T n k (unary (leaf_tag variable) a)).
Proof.
  assert (HU:derives G (envelope (exponent n (unary (leaf_tag variable) a)) (unary (leaf_tag variable) a)))
    by (apply input_envelope,extend_left).
  eapply introduce;[exact HU|].
  eapply (ArithmeticShiftConstructors.copy _ variable);[exact MT| |exact HL|].
  - exact (lift_fact G B S W T Natural [a;i] HC MS MT HN).
  - exact (head_bound G B S W n k _ _ HC HK HF HU).
Defined.
Definition above G B S W T n k a i (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n))
  (HN:derives G (fact S (Succ B) Natural [a;i])) (HF:derives G (fact S (Succ B) Scope [n;unary TVar a]))
  (HI:derives G (Le (Succ i) n)) (HL:derives G (Le k i)) : derives G (certificate W T n k (unary TVar a)).
Proof.
  pose proof (lift_fact G B S W T Natural [a;i] HC MS MT HN) as Hnum.
  pose proof (renaming _ _ Datatypes.S MT) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HK) as PK.
  pose proof (renaming _ _ Datatypes.S HI) as PI.
  pose proof (renaming _ _ Datatypes.S HL) as PL.
  pose proof (renaming _ _ Datatypes.S Hnum) as PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF;rewrite unary_rename in PF.
  eapply ex_elim;[apply ArithmeticNaturalTotality.natural_total;[exact MT|exact (numeric_capacity G B S W n _ _ HC HF HI)]|].
  unfold shift_formula;rewrite certificate_rename,unary_rename.
  match goal with |-derives ?C _=>
    assert (HU:derives C (envelope (exponent (shift_term n) (unary TVar (shift_term a))) (unary TVar (Var 0))))
  end.
  - eapply leaf_envelope.
    + apply under;exact PI.
    + eapply transitive;[|apply ArithmeticPairDeductions.tag_bound].
      exact (ArithmeticNumeralDeductions.order 32 1 ltac:(lia) _).
    + eapply and_left;eapply and_right;apply here.
  - eapply introduce;[exact HU|].
    eapply ArithmeticShiftConstructors.above;
      [apply under;exact PM|apply under;exact PN|eapply and_right;eapply and_right;apply here|apply under;exact PL|].
    eapply head_bound;[apply under;exact PC|apply under;exact PK|apply under;exact PF|exact HU].
Defined.
Definition variable G B S W T n k a i (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n))
  (HN:derives G (fact S (Succ B) Natural [a;i])) (HF:derives G (fact S (Succ B) Scope [n;unary TVar a]))
  (HI:derives G (Le (Succ i) n)) : derives G (certificate W T n k (unary TVar a)).
Proof.
  eapply or_elim;[apply (compare G k i)| |].
  - eapply above;[apply under;exact MS|apply under;exact MT|apply under;exact HC|apply under;exact HK|
      apply under;exact HN|apply under;exact HF|apply under;exact HI|apply here].
  - eapply (copy _ true);[apply under;exact MS|apply under;exact MT|apply under;exact HC|apply under;exact HK|
      apply under;exact HN|apply under;exact HF|apply here].
Defined.
End ArithmeticShiftTotalityLeaves.
Print Assumptions ArithmeticShiftTotalityLeaves.copy.
Print Assumptions ArithmeticShiftTotalityLeaves.variable.

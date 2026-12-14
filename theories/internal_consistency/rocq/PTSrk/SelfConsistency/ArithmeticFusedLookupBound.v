(** A lookup used by a generated substitution can be observed in a different
    original checker model from the context. Bound its actual type field by
    completing that context. The carriers need no comparison premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticContextLookupModelSyntax
 ArithmeticContextLookupRecovery.
Module ArithmeticFusedLookupBound.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticContextLookupModelSyntax.ArithmeticContextLookupModelSyntax.

Definition with_completion G B R T W U n D i A
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (model (completion_limit B) T (Succ (completion_limit B))))
 (MU:derives G (model W U (Succ W)))
 (HC:derives G (fact R (Succ B) Context [n;D])) (HI:derives G (Le (Succ i) n))
 (HL:derives G (fact U (Succ W) Lookup [D;i;A])) :
 derives G (Le A (completion_limit B)).
Proof.
 pose proof (renaming _ _ S MR) as PR; rewrite model_rename in PR.
 pose proof (renaming _ _ S MT) as PT; rewrite model_rename in PT.
 pose proof (renaming _ _ S MU) as PU; rewrite model_rename in PU.
 pose proof (renaming _ _ S HC) as PC; rewrite fact_rename in PC.
 pose proof (renaming _ _ S HI) as PI.
 pose proof (renaming _ _ S HL) as PL; rewrite fact_rename in PL.
 cbn [rename_formula rename_term map] in PR,PT,PU,PC,PI,PL.
 rewrite !completion_limit_rename in PT.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G
  (Add W (completion_limit B)) (Succ (Add W (completion_limit B))))|].
 unfold shift_formula,shift_term;cbn [rename_formula rename_term];rewrite completion_limit_rename.
 apply reflects.
 refine (field_bound _ _ _ Lookup [shift_term D;shift_term i;shift_term A] 2 _).
 eapply (ArithmeticContextLookupRecovery.recover _ _ _ _ _ (Add (shift_term W) (completion_limit (shift_term B))) (Var 0) (shift_term n));
 [apply under;exact PR|apply under;exact PT| |apply reflexive|apply ArithmeticDigitBounds.extend_left|
  apply under;exact PC|apply under;exact PI|].
 - match goal with |- derives (?F :: ?C) _ => pose proof (and_right _ _ _ (here C F)) as MX end.
   unfold shift_term in MX;cbn [rename_term] in MX;try rewrite !completion_limit_rename in MX;exact MX.
 - eapply ArithmeticModelCarrier.original_fact;
   [apply ArithmeticAdditionCancellation.extend_right|apply under;exact PU| |apply under;exact PL].
   match goal with |- derives (?F :: ?C) _ => pose proof (and_right _ _ _ (here C F)) as MX end.
   unfold shift_term in MX;cbn [rename_term] in MX;try rewrite !completion_limit_rename in MX;exact MX.
Defined.

Definition field G B R W U n D i A (MR:derives G (model B R (Succ B)))
 (MU:derives G (model W U (Succ W))) (HC:derives G (fact R (Succ B) Context [n;D]))
 (HI:derives G (Le (Succ i) n)) (HL:derives G (fact U (Succ W) Lookup [D;i;A])) :
 derives G (Le A (completion_limit B)).
Proof.
 pose proof (renaming _ _ S MR) as PR; rewrite model_rename in PR.
 pose proof (renaming _ _ S MU) as PU; rewrite model_rename in PU.
 pose proof (renaming _ _ S HC) as PC; rewrite fact_rename in PC.
 pose proof (renaming _ _ S HI) as PI.
 pose proof (renaming _ _ S HL) as PL; rewrite fact_rename in PL.
 cbn [rename_formula rename_term map] in PR,PU,PC,PI,PL.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (completion_limit B)
 (Succ (completion_limit B)))|].
 unfold shift_formula;cbn [rename_formula];rewrite completion_limit_rename.
 eapply (with_completion _ _ _ (Var 0));
 [apply under;exact PR| |apply under;exact PU|apply under;exact PC|apply under;exact PI|apply under;exact PL].
 match goal with |- derives (?F :: ?C) _ => pose proof (and_right _ _ _ (here C F)) as MT end.
 unfold shift_term in MT;cbn [rename_term] in MT;try rewrite !completion_limit_rename in MT;exact MT.
Defined.
End ArithmeticFusedLookupBound.
Print Assumptions ArithmeticFusedLookupBound.field.

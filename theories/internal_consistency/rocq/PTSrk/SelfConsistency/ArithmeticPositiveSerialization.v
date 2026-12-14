(** Every original Positive fact has a bounded original Binary witness.
    The source-code induction and all constructor capacities are discharged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticPairDeductions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticHornCases
  ArithmeticPositiveCases ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationTotalitySyntax
  ArithmeticSerializationAtoms ArithmeticSerializationStructural.
Module ArithmeticPositiveSerialization.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticHornCases.ArithmeticHornCases ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax
  ArithmeticSerializationTotalitySyntax.ArithmeticSerializationTotalitySyntax.
Definition one_step G B R W T t n (HM:derives G (model W T (Succ W))) (HC:derives G (Le (limit B) W))
  (HF:derives G (fact R (Succ B) Positive [t;n])) :
  branch positive_one G B R (Succ B) (invoke Positive [t;n]) (certificate W T t).
Proof.
  change (derives (matrix positive_one R (Succ B) (invoke Positive [t;n])::G) (raise 0 (certificate W T t))).
  rewrite raise_zero.
  pose proof (first_argument _ _ _ _ _ _ (one_head _ R (Succ B) t n (here G _))) as HI.
  eapply input_equal;[exact HI|].
  apply (ArithmeticSerializationAtoms.atom_certificate _ POne);[apply under;exact HM|].
  eapply (source_capacity _ Positive false);[apply under;exact HC|].
  eapply two_equal;[apply symmetry;exact HI|apply eq_reflexivity|apply under;exact HF].
Defined.
Definition digit_step G odd B R W T t n (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Positive false B R W T) t))
  (HF:derives G (fact R (Succ B) Positive [t;n])) :
  branch (digit_clause odd) G B R (Succ B) (invoke Positive [t;n]) (certificate W T t).
Proof.
  pose proof (push 2 B G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 2 B G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch;rewrite locals;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (digit_head C odd R (Succ B) t n (here _ _)) as HE;
    pose proof (first_argument _ _ _ _ _ _ HE) as HI;
    pose proof (digit_fact C odd R (Succ B) (invoke Positive [t;n]) (here _ _)) as Hchild
  end.
  eapply input_equal;[exact HI|].
  apply ArithmeticSerializationStructural.unary_certificate;[apply under;exact PM| |].
  - eapply (source_capacity _ Positive false);[apply under;exact PC|].
    eapply two_equal;[apply symmetry;exact HI|apply eq_reflexivity|apply under;exact PF].
  - eapply (use_at _ Positive false);[eapply prior_value;[apply under;exact PP|]|exact Hchild].
    eapply right_equality;[exact HI|apply ArithmeticPairDeductions.right_bound].
Defined.
Definition point_step G B R W T t n (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Positive false B R W T) t))
  (HF:derives G (fact R (Succ B) Positive [t;n])) : derives G (certificate W T t).
Proof.
  eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [positive_one;positive_even;positive_odd] G B R (Succ B) (invoke Positive [t;n]) (certificate W T t)).
  split;[exact (one_step G B R W T t n MT HC HF)|].
  split;[exact (digit_step G false B R W T t n MT HC HP HF)|].
  split;[exact (digit_step G true B R W T t n MT HC HP HF)|exact tt].
Defined.
Definition at_step G B R W T t (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Positive false B R W T) t)) :
  derives G (at_code Positive false B R W T t).
Proof.
  pose proof (push 1 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 1 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply point_step;[relax PS|relax PT|relax PC|relax PP|apply here].
Defined.
Definition all_total G B R W T (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) : derives G (All (property Positive false B R W T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MS) as PS;rewrite model_rename in PS.
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PS|apply under;exact PT|apply under;exact PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property Positive false B R W T)) end;apply here.
Defined.
Definition serialize G B R W T t n (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Positive [t;n])) : derives G (certificate W T t).
Proof. pose proof (all_elim G _ t (all_total G B R W T MS MT HC)) as H;rewrite property_inst in H;
  exact (use_at G Positive false B R W T t n H HF). Defined.
End ArithmeticPositiveSerialization.
Print Assumptions ArithmeticPositiveSerialization.all_total.
Print Assumptions ArithmeticPositiveSerialization.serialize.

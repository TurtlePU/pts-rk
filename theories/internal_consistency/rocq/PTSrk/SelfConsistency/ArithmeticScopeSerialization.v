(** Every original Scope fact yields an original Binary witness and Code
    guard in a fixed explicit larger model. All source induction is internal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticBinaryConstructors
  ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationTotalitySyntax ArithmeticSerializationStructural ArithmeticScopeSerializationSteps.
Module ArithmeticScopeSerialization.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax
  ArithmeticSerializationTotalitySyntax.ArithmeticSerializationTotalitySyntax ArithmeticScopeSerializationSteps.ArithmeticScopeSerializationSteps.
Definition point_step G B R W T n t (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Scope true B R W T) t))
  (HF:derives G (fact R (Succ B) Scope [n;t])) : derives G (certificate W T t).
Proof.
  eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application]
    G B R (Succ B) (invoke Scope [n;t]) (certificate W T t)).
  split;[exact (leaf_step G false B R W T n t MS MT HC HF)|].
  split;[exact (leaf_step G true B R W T n t MS MT HC HF)|].
  split;[exact (node_step G PiNode B R W T n t MT HC HP HF)|].
  split;[exact (node_step G LamNode B R W T n t MT HC HP HF)|].
  split;[exact (node_step G AppNode B R W T n t MT HC HP HF)|exact tt].
Defined.
Definition at_step G B R W T t (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Scope true B R W T) t)) :
  derives G (at_code Scope true B R W T t).
Proof.
  pose proof (push 1 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 1 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply point_step;[relax PS|relax PT|relax PC|relax PP|apply here].
Defined.
Definition all_total G B R W T (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) : derives G (All (property Scope true B R W T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MS) as PS;rewrite model_rename in PS.
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PS|apply under;exact PT|apply under;exact PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property Scope true B R W T)) end;apply here.
Defined.
Definition serialize G B R W T n t (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Scope [n;t])) : derives G (certificate W T t).
Proof. pose proof (all_elim G _ t (all_total G B R W T MS MT HC)) as H;rewrite property_inst in H;
  exact (use_at G Scope true B R W T t n H HF). Defined.
Definition scope_code G B R W T n t (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Scope [n;t])) : derives G (fact T (Succ W) Code [t]).
Proof. apply ArithmeticSerializationStructural.certificate_code;[exact MT|
  exact (source_capacity G Scope true B R W t n HC HF)|exact (serialize G B R W T n t MS MT HC HF)]. Defined.
End ArithmeticScopeSerialization.
Print Assumptions ArithmeticScopeSerialization.all_total.
Print Assumptions ArithmeticScopeSerialization.serialize.
Print Assumptions ArithmeticScopeSerialization.scope_code.

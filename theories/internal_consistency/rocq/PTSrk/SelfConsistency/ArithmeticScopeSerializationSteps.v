(** Literal Scope clauses serialize all annotations and children. Numeral
    leaves use the already proved Natural construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornProofs ArithmeticGroundHornSyntax ArithmeticHornCases
  ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews
  ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationTotalitySyntax ArithmeticSerializationStructural ArithmeticNaturalSerialization.
Module ArithmeticScopeSerializationSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors
  ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticSerializationBounds.ArithmeticSerializationBounds
  ArithmeticSerializationSyntax.ArithmeticSerializationSyntax ArithmeticSerializationTotalitySyntax.ArithmeticSerializationTotalitySyntax.
Definition leaf_step G variable B R W T n t (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Scope [n;t])) :
  branch (leaf_clause variable) G B R (Succ B) (invoke Scope [n;t]) (certificate W T t).
Proof.
  pose proof (push 3 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 3 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 3 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 3 B G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch;rewrite leaf_size;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (leaf_clause variable) R (Succ B) Scope [Var 0;unary (leaf_tag variable) (Var 1)]
      [n;t] 1 (leaf_head variable) (here _ _)) as HI;
    pose proof (leaf_natural C variable R (Succ B) (invoke Scope [n;t]) (here _ _)) as Hnum
  end.
  rewrite leaf_size in HI;cbn [nth] in HI.
  eapply input_equal;[exact HI|].
  apply ArithmeticSerializationStructural.unary_certificate;[apply under;exact PT| |].
  - eapply (source_capacity _ Scope true);[apply under;exact PC|].
    eapply two_equal;[apply eq_reflexivity|apply symmetry;exact HI|apply under;exact PF].
  - eapply ArithmeticNaturalSerialization.serialize;[apply under;exact PS|apply under;exact PT|apply under;exact PC|exact Hnum].
Defined.
Definition node_step G q B R W T n t (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Scope true B R W T) t))
  (HF:derives G (fact R (Succ B) Scope [n;t])) :
  branch (node_clause q) G B R (Succ B) (invoke Scope [n;t]) (certificate W T t).
Proof.
  pose proof (push 3 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 3 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 3 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 3 B G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch;rewrite node_size;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (node_clause q) R (Succ B) Scope [Var 0;binary (tag q) (Var 1) (Var 2)]
      [n;t] 1 (node_head q) (here _ _)) as HI;
    pose proof (first_scope C q R (Succ B) (invoke Scope [n;t]) (here _ _)) as HA;
    pose proof (second_scope C q R (Succ B) (invoke Scope [n;t]) (here _ _)) as HB
  end.
  rewrite node_size in HI;cbn [nth] in HI.
  eapply input_equal;[exact HI|].
  apply ArithmeticSerializationStructural.binary_certificate;[apply under;exact PT| | |].
  - eapply (source_capacity _ Scope true);[apply under;exact PC|].
    eapply two_equal;[apply eq_reflexivity|apply symmetry;exact HI|apply under;exact PF].
  - eapply (use_at _ Scope true);[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HI|apply first_bound]]|exact HA].
  - eapply (use_at _ Scope true);[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HI|apply second_bound]]|exact HB].
Defined.
End ArithmeticScopeSerializationSteps.
Print Assumptions ArithmeticScopeSerializationSteps.leaf_step.
Print Assumptions ArithmeticScopeSerializationSteps.node_step.

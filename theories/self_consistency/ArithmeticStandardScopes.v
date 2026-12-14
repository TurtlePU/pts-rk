(** Complete bounded source-scope recovery for counted standard reductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticReadbackScopeBounds
 ArithmeticStandardProgram ArithmeticStandardScopeSyntax ArithmeticStandardScopeSteps.
Module ArithmeticStandardScopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticStandardScopeSyntax.ArithmeticStandardScopeSyntax ArithmeticStandardScopeSteps.ArithmeticStandardScopeSteps.
Definition point_step G V S P H N T B R W U u n t j
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HB:derives G (Le (ArithmeticReadbackScopeBounds.limit Zero P) W))
 (HP:derives G (before (property V S W U) u))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (HS:derives G (fact U (Succ W) Scope [n;u])) : derives G (fact U (Succ W) Scope [n;t]).
Proof.
 eapply ArithmeticStandardProgram.cases;[|exact MS|exact HF].
 split;[exact (leaf_branch G V S P H N T B R W U StructuralCodes.TSort n t j u MR MU MT MH HC HS)|].
 split;[exact (leaf_branch G V S P H N T B R W U StructuralCodes.TVar n t j u MR MU MT MH HC HS)|].
 split;[exact (node_branch G PiNode V S P H N T B R W U n t j u MR MU MT MH HC HB HP HS)|].
 split;[exact (node_branch G LamNode V S P H N T B R W U n t j u MR MU MT MH HC HB HP HS)|].
 split;[exact (node_branch G AppNode V S P H N T B R W U n t j u MR MU MT MH HC HB HP HS)|exact tt].
Defined.
Definition at_step G V S P H N T B R W U u
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HB:derives G (Le (ArithmeticReadbackScopeBounds.limit Zero P) W))
 (HP:derives G (before (property V S W U) u)) : derives G (at_code V S W U u).
Proof.
 pose proof (push 3 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 3 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 3 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 3 V G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 3 V G _ MS) as PS;unfold raise in PS;rewrite ArithmeticStandardProgram.model_rename in PS.
 pose proof (push 3 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticReadbackScopeBounds.limit_rename in PC.
 pose proof (push 3 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticReadbackScopeBounds.limit_rename in PB;cbn [rename_term] in PB.
 pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PR|relax PU|relax PT|relax PH|relax PS|relax PC|relax PB|relax PP|apply under,here|apply here].
Defined.
Definition all_scoped G V S P H N T B R W U
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HB:derives G (Le (ArithmeticReadbackScopeBounds.limit Zero P) W)) : derives G (All (property V S W U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticStandardProgram.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticReadbackScopeBounds.limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB;rewrite ArithmeticReadbackScopeBounds.limit_rename in PB;cbn [rename_term] in PB.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PR|apply under;exact PU|apply under;exact PT|apply under;exact PH|apply under;exact PS|apply under;exact PC|apply under;exact PB|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V S W U)) end;apply here.
Defined.
Definition source_scope G V S P H N T B R W U u n t j
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HB:derives G (Le (ArithmeticReadbackScopeBounds.limit Zero P) W))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u))
 (HS:derives G (fact U (Succ W) Scope [n;u])) : derives G (fact U (Succ W) Scope [n;t]).
Proof.
 pose proof (all_elim G _ u (all_scoped G V S P H N T B R W U MR MU MT MH MS HC HB)) as K;rewrite property_inst in K.
 exact (use_at G V S W U u n t j K HF HS).
Defined.
End ArithmeticStandardScopes.
Print Assumptions ArithmeticStandardScopes.all_scoped.
Print Assumptions ArithmeticStandardScopes.source_scope.

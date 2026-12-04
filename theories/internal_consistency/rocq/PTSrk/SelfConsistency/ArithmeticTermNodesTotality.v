(** Every accepted ORIGINAL scope fact constructs a positive bounded structural
    count. The proof uses bounded induction on the original annotated term code;
    its one auxiliary least graph is fixed throughout. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticTermNodesBounds
 ArithmeticTermNodesProgram ArithmeticTermNodesProgram ArithmeticTermNodesSyntax ArithmeticTermNodesConstructors.
Module ArithmeticTermNodesTotality.
Import ListNotations StructuralCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion
 ArithmeticHornCases.ArithmeticHornCases
 ArithmeticClauseArguments.ArithmeticClauseArguments
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticScopeConstructors.ArithmeticScopeConstructors
 ArithmeticScopeClauseViews.ArithmeticScopeClauseViews
 ArithmeticTermNodesSyntax.ArithmeticTermNodesSyntax.
Definition leaf_branch G W T V S (variable:bool) n t
 (MS:derives G (ArithmeticTermNodesProgram.model V S))
 (CS:derives G (Le (ArithmeticTermNodesBounds.limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;t])) :
 branch (leaf_clause variable) G W T (Succ W) (invoke Scope [n;t]) (result V S t).
Proof.
 pose proof (push 3 W G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticTermNodesProgram.model_rename in PS;cbn [rename_term map] in PS.
 pose proof (push 3 W G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticTermNodesBounds.limit_rename in PC;cbn [rename_term map] in PC.
 pose proof (push 3 W G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite fact_rename in PF;cbn [rename_term map] in PF.
 unfold branch;rewrite leaf_size;unfold raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_clause variable) T (Succ W) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 0 (leaf_head variable) (here _ _)) as EN;
 pose proof (argument C (leaf_clause variable) T (Succ W) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 1 (leaf_head variable) (here _ _)) as ET
 end.
 rewrite leaf_size in EN,ET.
 match goal with |-derives ?C _=>assert (LOCAL:derives C (fact (up 3 T) (Succ (up 3 W)) Scope [Var 0;unary (leaf_tag variable) (Var 1)])) end.
 { eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply under;exact PF]. }
 eapply input_equal;[exact ET|].
 eapply ArithmeticTermNodesConstructors.leaf;[apply under;exact PS|apply under;exact PC|exact LOCAL].
Defined.
Definition node_branch G W T V S q n t
 (MS:derives G (ArithmeticTermNodesProgram.model V S))
 (CS:derives G (Le (ArithmeticTermNodesBounds.limit W) V))
 (HP:derives G (before (property W T V S) t))
 (HF:derives G (fact T (Succ W) Scope [n;t])) :
 branch (node_clause q) G W T (Succ W) (invoke Scope [n;t]) (result V S t).
Proof.
 pose proof (push 3 W G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticTermNodesProgram.model_rename in PS;cbn [rename_term map] in PS.
 pose proof (push 3 W G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticTermNodesBounds.limit_rename in PC;cbn [rename_term map] in PC.
 pose proof (push 3 W G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite fact_rename in PF;cbn [rename_term map] in PF.
 pose proof (push 3 W G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term map] in PP.
 unfold branch;rewrite node_size;unfold raise;rewrite result_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 0 (node_head q) (here _ _)) as EN;
 pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 (node_head q) (here _ _)) as ET
 end.
 rewrite node_size in EN,ET.
 match goal with |-derives ?C _=>assert (LOCAL:derives C (fact (up 3 T) (Succ (up 3 W)) Scope [Var 0;binary (tag q) (Var 1) (Var 2)])) end.
 { eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply under;exact PF]. }
 eapply input_equal;[exact ET|].
 eapply ArithmeticTermNodesConstructors.node;[apply under;exact PS|apply under;exact PC|exact LOCAL| |].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply first_bound]]|].
   exact (first_scope _ q T (Succ W) (invoke Scope [n;t]) (here _ _)).
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply second_bound]]|].
   exact (second_scope _ q T (Succ W) (invoke Scope [n;t]) (here _ _)).
Defined.
Definition point_step G W T V S n t
 (MT:derives G (model W T (Succ W)))
 (MS:derives G (ArithmeticTermNodesProgram.model V S))
 (CS:derives G (Le (ArithmeticTermNodesBounds.limit W) V))
 (HP:derives G (before (property W T V S) t))
 (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (result V S t).
Proof.
 eapply checker;[|exact MT|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [leaf_clause false;leaf_clause true;node_clause PiNode;node_clause LamNode;node_clause AppNode]
 G W T (Succ W) (invoke Scope [n;t]) (result V S t)).
 split;[eapply leaf_branch;eassumption|].
 split;[eapply leaf_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|exact tt].
Defined.
Definition at_step G W T V S t
 (MT:derives G (model W T (Succ W)))
 (MS:derives G (ArithmeticTermNodesProgram.model V S))
 (CS:derives G (Le (ArithmeticTermNodesBounds.limit W) V))
 (HP:derives G (before (property W T V S) t)) : derives G (at_code W T V S t).
Proof.
 pose proof (push 1 W G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticTermNodesProgram.model_rename in PS;cbn [rename_term map] in PS.
 pose proof (push 1 W G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticTermNodesBounds.limit_rename in PC;cbn [rename_term map] in PC.
 pose proof (push 1 W G _ MT) as PT;unfold raise in PT;cbn [rename_formula] in PT;rewrite model_rename in PT;cbn [rename_term map] in PT.
 pose proof (push 1 W G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term map] in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PT|relax PS|relax PC|relax PP|apply here].
Defined.
Definition all_nodes G W T V S
 (MT:derives G (model W T (Succ W)))
 (MS:derives G (ArithmeticTermNodesProgram.model V S))
 (CS:derives G (Le (ArithmeticTermNodesBounds.limit W) V)) : derives G (All (property W T V S)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;cbn [rename_formula] in PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticTermNodesProgram.model_rename in PS;cbn [rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S CS) as PC;cbn [rename_formula] in PC;rewrite ArithmeticTermNodesBounds.limit_rename in PC;cbn [rename_term] in PC.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PT|apply under;exact PS|apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T V S)) end;apply here.
Defined.
Definition total G W T V S n t
 (MT:derives G (model W T (Succ W)))
 (MS:derives G (ArithmeticTermNodesProgram.model V S))
 (CS:derives G (Le (ArithmeticTermNodesBounds.limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (result V S t).
Proof.
 pose proof (all_elim G _ t (all_nodes G W T V S MT MS CS)) as K;rewrite property_inst in K.
 exact (use_at G W T V S t n K HF).
Defined.
End ArithmeticTermNodesTotality.
Print Assumptions ArithmeticTermNodesTotality.all_nodes.
Print Assumptions ArithmeticTermNodesTotality.total.

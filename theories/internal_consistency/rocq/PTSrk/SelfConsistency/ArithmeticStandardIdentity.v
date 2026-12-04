(** Counted standard identity from every accepted ORIGINAL scope fact,
    proved by bounded induction on the annotated term code. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStandardBounds
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardIdentitySyntax ArithmeticStandardIdentityConstructors.
Module ArithmeticStandardIdentity.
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
 ArithmeticStandardIdentitySyntax.ArithmeticStandardIdentitySyntax.
Definition leaf_branch G W T U R m H V S (variable:bool) n t
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;t])) :
 branch (leaf_clause variable) G W T (Succ W) (invoke Scope [n;t]) (ArithmeticStandardProgram.fact V S n t Zero t).
Proof.
 pose proof (push 3 W G _ MH) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term map] in PM.
 pose proof (push 3 W G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticStandardProgram.model_rename in PS;cbn [rename_term map] in PS.
 pose proof (push 3 W G _ CH) as PH;unfold raise in PH;cbn [rename_formula] in PH;rewrite ArithmeticStandardBounds.limit_rename in PH;cbn [rename_term map] in PH.
 pose proof (push 3 W G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticStandardBounds.limit_rename in PC;cbn [rename_term map] in PC.
 pose proof (push 3 W G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite fact_rename in PF;cbn [rename_term map] in PF.
 unfold branch;rewrite leaf_size;unfold raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_clause variable) T (Succ W) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 0 (leaf_head variable) (here _ _)) as EN;
 pose proof (argument C (leaf_clause variable) T (Succ W) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 1 (leaf_head variable) (here _ _)) as ET
 end.
 rewrite leaf_size in EN,ET.
 match goal with |-derives ?C _=>assert (LOCAL:derives C (fact (up 3 T) (Succ (up 3 W)) Scope [Var 0;unary (leaf_tag variable) (Var 1)])) end.
 { eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply under;exact PF]. }
 eapply ArithmeticStandardBounds.transport;[exact EN|exact ET|apply eq_reflexivity|exact ET|].
 eapply ArithmeticStandardIdentityConstructors.leaf;[apply under;exact PM|apply under;exact PS|apply under;exact PH|apply under;exact PC|exact LOCAL].
Defined.
Definition node_branch G W T U R m H V S q n t
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HP:derives G (before (property W T V S) t))
 (HF:derives G (fact T (Succ W) Scope [n;t])) :
 branch (node_clause q) G W T (Succ W) (invoke Scope [n;t]) (ArithmeticStandardProgram.fact V S n t Zero t).
Proof.
 pose proof (push 3 W G _ MH) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term map] in PM.
 pose proof (push 3 W G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticStandardProgram.model_rename in PS;cbn [rename_term map] in PS.
 pose proof (push 3 W G _ CH) as PH;unfold raise in PH;cbn [rename_formula] in PH;rewrite ArithmeticStandardBounds.limit_rename in PH;cbn [rename_term map] in PH.
 pose proof (push 3 W G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticStandardBounds.limit_rename in PC;cbn [rename_term map] in PC.
 pose proof (push 3 W G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite fact_rename in PF;cbn [rename_term map] in PF.
 pose proof (push 3 W G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term map] in PP.
 unfold branch;rewrite node_size;unfold raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 0 (node_head q) (here _ _)) as EN;
 pose proof (argument C (node_clause q) T (Succ W) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 (node_head q) (here _ _)) as ET
 end.
 rewrite node_size in EN,ET.
 match goal with |-derives ?C _=>assert (LOCAL:derives C (fact (up 3 T) (Succ (up 3 W)) Scope [Var 0;binary (tag q) (Var 1) (Var 2)])) end.
 { eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ET|apply under;exact PF]. }
 eapply ArithmeticStandardBounds.transport;[exact EN|exact ET|apply eq_reflexivity|exact ET|].
 eapply ArithmeticStandardIdentityConstructors.node;[apply under;exact PM|apply under;exact PS|apply under;exact PH|apply under;exact PC|exact LOCAL| |].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply first_bound]]|].
   exact (first_scope _ q T (Succ W) (invoke Scope [n;t]) (here _ _)).
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply second_bound]]|].
   exact (second_scope _ q T (Succ W) (invoke Scope [n;t]) (here _ _)).
Defined.
Definition point_step G W T U R m H V S n t
 (MT:derives G (model W T (Succ W)))
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HP:derives G (before (property W T V S) t))
 (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (ArithmeticStandardProgram.fact V S n t Zero t).
Proof.
 eapply checker;[|exact MT|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [leaf_clause false;leaf_clause true;node_clause PiNode;node_clause LamNode;node_clause AppNode]
 G W T (Succ W) (invoke Scope [n;t]) (ArithmeticStandardProgram.fact V S n t Zero t)).
 split;[eapply leaf_branch;eassumption|].
 split;[eapply leaf_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|exact tt].
Defined.
Definition at_step G W T U R m H V S t
 (MT:derives G (model W T (Succ W)))
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HP:derives G (before (property W T V S) t)) : derives G (at_code W T V S t).
Proof.
 pose proof (push 1 W G _ MH) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term map] in PM.
 pose proof (push 1 W G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite ArithmeticStandardProgram.model_rename in PS;cbn [rename_term map] in PS.
 pose proof (push 1 W G _ CH) as PH;unfold raise in PH;cbn [rename_formula] in PH;rewrite ArithmeticStandardBounds.limit_rename in PH;cbn [rename_term map] in PH.
 pose proof (push 1 W G _ CS) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticStandardBounds.limit_rename in PC;cbn [rename_term map] in PC.
 pose proof (push 1 W G _ MT) as PT;unfold raise in PT;cbn [rename_formula] in PT;rewrite model_rename in PT;cbn [rename_term map] in PT.
 pose proof (push 1 W G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term map] in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PT|relax PM|relax PS|relax PH|relax PC|relax PP|apply here].
Defined.
Definition all_identity G W T U R m H V S
 (MT:derives G (model W T (Succ W)))
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V)) : derives G (All (property W T V S)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;cbn [rename_formula] in PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MH) as PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S MS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticStandardProgram.model_rename in PS;cbn [rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S CH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticStandardBounds.limit_rename in PH;cbn [rename_term] in PH.
 pose proof (renaming _ _ Datatypes.S CS) as PC;cbn [rename_formula] in PC;rewrite ArithmeticStandardBounds.limit_rename in PC;cbn [rename_term] in PC.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PT|apply under;exact PM|apply under;exact PS|apply under;exact PH|apply under;exact PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T V S)) end;apply here.
Defined.
Definition identity G W T U R m H V S n t
 (MT:derives G (model W T (Succ W)))
 (MH:derives G (ArithmeticHeadPathProgram.model U R m H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ U) S))
 (CH:derives G (Le (ArithmeticStandardBounds.limit W) U))
 (CS:derives G (Le (ArithmeticStandardBounds.limit W) V))
 (HF:derives G (fact T (Succ W) Scope [n;t])) : derives G (ArithmeticStandardProgram.fact V S n t Zero t).
Proof.
 pose proof (all_elim G _ t (all_identity G W T U R m H V S MT MH MS CH CS)) as K;rewrite property_inst in K.
 exact (use_at G W T V S t n K HF).
Defined.
End ArithmeticStandardIdentity.
Print Assumptions ArithmeticStandardIdentity.all_identity.
Print Assumptions ArithmeticStandardIdentity.identity.

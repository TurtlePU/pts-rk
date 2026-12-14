(** Bounded EA induction constructs counts for every actual source worker fact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkLeaves ArithmeticWorkerWorkBranches.
Module ArithmeticWorkerWorkCoverage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkLeaves.ArithmeticWorkerWorkLeaves ArithmeticWorkerWorkBranches.ArithmeticWorkerWorkBranches.

Definition point_step G V Source d R T p op xs (HL:length xs=arity op)
 (HS:derives G (ArithmeticHereditaryFacts.model V Source d R (Succ V)))
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p))
 (HZ:derives G (Le (phase op V xs) p)) (HF:derives G (source_fact V R op xs)) :
 derives G (result V (limit V) T op xs).
Proof.
 eapply (ArithmeticHereditaryFacts.cases G (original op) V Source d R (Succ V) xs);
 [|exact HS|exact HF].
 destruct op.
 - split.
   { eapply (leaf_branch G V Source d R T Replace xs ArithmeticHereditaryProgram.replace_sort [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] 0);
     [exact HL|reflexivity|reflexivity|reflexivity|cbn;lia|reflexivity|exact HM|exact HF]. }
   split.
   { eapply (leaf_branch G V Source d R T Replace xs ArithmeticHereditaryProgram.replace_variable [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] 1);
     [exact HL|reflexivity|reflexivity|reflexivity|cbn;lia|reflexivity|exact HM|exact HF]. }
   split.
   { eapply binder_pi_branch;eassumption. }
   split.
   { eapply binder_lambda_branch;eassumption. }
   split.
   { eapply application_branch;eassumption. }
   exact tt.
 - split.
   { eapply (leaf_branch G V Source d R T Apply xs (ArithmeticHereditaryProgram.apply_leaf TSort) [Var 0;Var 1;unary TSort (Var 2);Var 3;binary TApp (unary TSort (Var 2)) (Var 3)] 5);
     [exact HL|reflexivity|reflexivity|reflexivity|cbn;lia|reflexivity|exact HM|exact HF]. }
   split.
   { eapply (leaf_branch G V Source d R T Apply xs (ArithmeticHereditaryProgram.apply_leaf TVar) [Var 0;Var 1;unary TVar (Var 2);Var 3;binary TApp (unary TVar (Var 2)) (Var 3)] 6);
     [exact HL|reflexivity|reflexivity|reflexivity|cbn;lia|reflexivity|exact HM|exact HF]. }
   split.
   { eapply (leaf_branch G V Source d R T Apply xs (ArithmeticHereditaryProgram.apply_node TPi) [Var 0;Var 1;binary TPi (Var 2) (Var 3);Var 4;binary TApp (binary TPi (Var 2) (Var 3)) (Var 4)] 7);
     [exact HL|reflexivity|reflexivity|reflexivity|cbn;lia|reflexivity|exact HM|exact HF]. }
   split.
   { eapply (leaf_branch G V Source d R T Apply xs (ArithmeticHereditaryProgram.apply_node TApp) [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 4;binary TApp (binary TApp (Var 2) (Var 3)) (Var 4)] 8);
     [exact HL|reflexivity|reflexivity|reflexivity|cbn;lia|reflexivity|exact HM|exact HF]. }
   split.
   { eapply beta_branch;eassumption. }
   exact tt.
 - split.
   { eapply substitution_branch;eassumption. }
   exact tt.
Defined.
Definition at_step G V Source d R T p op
 (HS:derives G (ArithmeticHereditaryFacts.model V Source d R (Succ V)))
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HP:derives G (before (property V R (limit V) T) p)) :
 derives G (at_op V R (limit V) T op p).
Proof.
 pose proof (push (arity op) V G _ HS) as PS;unfold raise in PS;rewrite ArithmeticHereditaryFacts.model_rename in PS.
 pose proof (push (arity op) V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push (arity op) V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename,limit_rename in PP.
 unfold at_op,up;rewrite limit_rename.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[destruct op;reflexivity|relax PS|relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_counts G V Source d R T
 (HS:derives G (ArithmeticHereditaryFacts.model V Source d R (Succ V)))
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V)))) :
 derives G (All (property V R (limit V) T)).
Proof.
 apply course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite ArithmeticHereditaryFacts.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename,!limit_rename in PM.
 apply all_intro,imp_intro;unfold property,joint.
 apply and_intro;[|apply and_intro];eapply at_step;try (apply under;exact PS);try (apply under;exact PM).
 all: match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V R (limit V) T)) end;apply here.
Defined.
Definition coverage G V Source d R T op xs (HL:length xs=arity op)
 (HS:derives G (ArithmeticHereditaryFacts.model V Source d R (Succ V)))
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HF:derives G (source_fact V R op xs)) : derives G (result V (limit V) T op xs).
Proof.
 pose proof (all_elim G _ (phase op V xs) (all_counts G V Source d R T HS HM)) as H;rewrite property_inst in H.
 eapply use_at;[exact HL| |apply reflexive|exact HF].
 destruct op;[eapply and_left|eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact H.
Defined.
End ArithmeticWorkerWorkCoverage.

(** One bounded certificate-code induction derives shape from actual
    ReadN, ReadA and WeakTarget facts in their original finite model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackShapeSyntax ArithmeticReadbackShapeBranches.
Module ArithmeticReadbackShapes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax ArithmeticReadbackShapeBranches.ArithmeticReadbackShapeBranches.

Definition point_step G V R width T k n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d)) (HF:derives G (source V T k n t d v)) :
 derives G (shape V T k d).
Proof.
 eapply (ArithmeticNormalizedFacts.cases G (source_op k) V R width T (Succ V) [n;t;d;v]);[|exact HM|exact HF].
 destruct k.
 - split;[eapply atomic_branch;eassumption|].
   split;[eapply lambda_branch;eassumption|].
   split;[eapply expand_branch;eassumption|exact tt].
 - split;[eapply sort_branch;eassumption|].
   split;[eapply variable_branch;eassumption|].
   split;[eapply product_branch;eassumption|].
   split;[eapply application_branch;eassumption|exact tt].
 - split;[eapply beta_branch;eassumption|].
   split;[eapply function_branch;eassumption|exact tt].
Defined.
Definition at_step G V R width T k d
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d)) : derives G (at_code V T k d).
Proof.
 pose proof (push 3 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_shapes G V R width T
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V))) : derives G (All (property V T)).
Proof.
 apply course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 apply all_intro,imp_intro;unfold property,joint.
 apply and_intro;[|apply and_intro];eapply at_step;try (relax PM).
 all: match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T)) end;apply here.
Defined.
Definition extract G V R width T k n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HF:derives G (source V T k n t d v)) : derives G (shape V T k d).
Proof.
 pose proof (all_elim G _ d (all_shapes G V R width T HM)) as HP;rewrite property_inst in HP.
 eapply use_at;[|exact HF].
 destruct k;[eapply and_left|eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact HP.
Defined.
Definition universal : derives [] (All (All (All (All
 (Imp (ArithmeticNormalizedFacts.model (Var 3) (Var 2) (Var 1) (Var 0) (Succ (Var 3)))
 (All (property (Var 3) (Var 0)))))))).
Proof. do 4 apply all_intro;apply imp_intro;eapply all_shapes;apply here. Defined.
End ArithmeticReadbackShapes.

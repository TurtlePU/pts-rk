(** Every literal EnvScope certificate carries a double-exponential lower
    bound on its environment code. The proof is bounded EA induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStrongInduction
 ArithmeticEnvironmentLengthBounds ArithmeticEnvironmentLengthSyntax.
Module ArithmeticEnvironmentLength.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticEnvironmentLengthBounds.ArithmeticEnvironmentLengthBounds ArithmeticEnvironmentLengthSyntax.ArithmeticEnvironmentLengthSyntax.
Definition empty_step G B W R T n k E :
 branch scope_empty G W R (Succ B) T (Succ W) (query EnvScope [n;k;E]) (Le (growth k) E).
Proof.
 unfold branch,raise;cbn [rename_formula];rewrite growth_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C scope_empty R (Succ B) T (Succ W) (slot EnvScope)
    [Var 0;Zero;atom GEmpty] [n;k;E] 1 eq_refl (here _ _)) as HK;
  pose proof (argument C scope_empty R (Succ B) T (Succ W) (slot EnvScope)
    [Var 0;Zero;atom GEmpty] [n;k;E] 2 eq_refl (here _ _)) as HE end.
 eapply right_equality;[exact HE|].
 eapply left_equality;[apply exponential,exponential;exact HK|apply empty].
Defined.
Definition extension_step G B W R T n k E (HP:derives G (before (property W T) E)) :
 branch scope_extension G W R (Succ B) T (Succ W) (query EnvScope [n;k;E]) (Le (growth k) E).
Proof.
 pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;cbn [rename_formula];rewrite growth_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C scope_extension R (Succ B) T (Succ W) (slot EnvScope)
    [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 1 eq_refl (here _ _)) as HK;
  pose proof (argument C scope_extension R (Succ B) T (Succ W) (slot EnvScope)
    [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 2 eq_refl (here _ _)) as HE;
  pose proof (recursive_premise C scope_extension R (Succ B) T (Succ W) (query EnvScope [n;k;E])
    0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
  assert (IH:derives C (at_code (up 4 W) (up 4 T) (Var 2)))
    by (eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]);
  pose proof (use_at C (up 4 W) (up 4 T) (Var 2) (Var 0) (Var 1) IH HC) as Hparent end.
 eapply right_equality;[exact HE|].
 eapply left_equality;[apply exponential,exponential;exact HK|apply extension;exact Hparent].
Defined.
Definition point_step G B W R T E n k
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) E))
 (HF:derives G (fact T (Succ W) EnvScope [n;k;E])) : derives G (Le (growth k) E).
Proof. eapply cases;[|exact HM|exact HF];split;[apply empty_step|split;[apply extension_step;exact HP|exact tt]]. Defined.
Definition at_step G B W R T E (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) E)) : derives G (at_code W T E).
Proof.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_lengths G B W R T (HM:derives G (model W R (Succ B) T (Succ W))) :
 derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition lower G B W R T n k E (HM:derives G (model W R (Succ B) T (Succ W)))
 (HF:derives G (fact T (Succ W) EnvScope [n;k;E])) : derives G (Le (growth k) E).
Proof.
 pose proof (all_elim G _ E (all_lengths G B W R T HM)) as HP;rewrite property_inst in HP.
 exact (use_at G W T E n k HP HF).
Defined.
Definition logarithmic G B W R T n k E e (HM:derives G (model W R (Succ B) T (Succ W)))
 (HF:derives G (fact T (Succ W) EnvScope [n;k;E])) (HE:derives G (Le E (Exp e))) :
 derives G (Le (Exp k) e).
Proof. exact (depth G k E e (lower G B W R T n k E HM HF) HE). Defined.
Definition prefix G B W R T n k E e d (HM:derives G (model W R (Succ B) T (Succ W)))
 (HF:derives G (fact T (Succ W) EnvScope [n;k;E])) (HE:derives G (Le E (Exp e)))
 (HD:derives G (Le d k)) : derives G (Le (Exp d) e).
Proof. exact (prefix_depth G d k E e HD (lower G B W R T n k E HM HF) HE). Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp (model (Var 5) (Var 4) (Succ (Var 6)) (Var 3) (Succ (Var 5)))
 (Imp (fact (Var 3) (Succ (Var 5)) EnvScope [Var 2;Var 1;Var 0]) (Le (growth (Var 1)) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 7 apply all_intro;do 2 apply imp_intro;eapply lower;[apply under,here|apply here]. Defined.
End ArithmeticEnvironmentLength.
Print Assumptions ArithmeticEnvironmentLength.lower.
Print Assumptions ArithmeticEnvironmentLength.logarithmic.
Print Assumptions ArithmeticEnvironmentLength.prefix.
Print Assumptions ArithmeticEnvironmentLength.universal.

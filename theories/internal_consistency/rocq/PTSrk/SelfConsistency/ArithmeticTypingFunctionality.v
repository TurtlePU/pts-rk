(** Auxiliary typing is functional inside EA. Smaller-subject induction
    discharges every recursive comparison; original syntax-operation and
    readback functionality supply the dependent cases. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticTreeDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingFunctionSyntax
  ArithmeticTypingLeafSteps ArithmeticTypingNodeSteps.
Module ArithmeticTypingFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax ArithmeticTypingLeafSteps.ArithmeticTypingLeafSteps
  ArithmeticTypingNodeSteps.ArithmeticTypingNodeSteps.
Definition point_step G V W R T k D t A B
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) Typing [k;D;t;A]))
  (HK:derives G (fact T (Succ V) Typing [k;D;t;B])) : derives G (Eq A B).
Proof.
  eapply cases;[|exact HM|exact HF].
  split;[exact (leaf_step G false V W R T k D t A B HL HM HK)|].
  split;[exact (leaf_step G true V W R T k D t A B HL HM HK)|].
  split;[exact (node_step G PiNode V W R T k D t A B HL HM HP HK)|].
  split;[exact (node_step G LamNode V W R T k D t A B HL HM HP HK)|].
  split;[exact (node_step G AppNode V W R T k D t A B HL HM HP HK)|exact tt].
Defined.
Definition at_step G V W R T t (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) (HP:derives G (before (property V T (Succ V)) t)) :
  derives G (at_code V T (Succ V) t).
Proof.
  pose proof (push 4 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 4 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax Hsource|relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_unique G V W R T (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) : derives G (All (property V T (Succ V))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact Hsource|apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T (Succ V))) end.
  apply here.
Defined.
Definition type_unique G V W R T k D t A B
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HF:derives G (fact T (Succ V) Typing [k;D;t;A]))
  (HK:derives G (fact T (Succ V) Typing [k;D;t;B])) : derives G (Eq A B).
Proof. pose proof (all_elim G _ t (all_unique G V W R T HL HM)) as H;rewrite property_inst in H;
  exact (use_at G V T t k D A B H HF HK). Defined.
Definition grade_unique G V W R T k D t a b
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HF:derives G (fact T (Succ V) Typing [k;D;t;ArithmeticCheckerProgram.ArithmeticCheckerProgram.unary TSort a]))
  (HK:derives G (fact T (Succ V) Typing [k;D;t;ArithmeticCheckerProgram.ArithmeticCheckerProgram.unary TSort b])) :
  derives G (Eq a b).
Proof. eapply unary_injective;eapply type_unique;[exact HL|exact HM|exact HF|exact HK]. Defined.
End ArithmeticTypingFunctionality.
Print Assumptions ArithmeticTypingFunctionality.all_unique.
Print Assumptions ArithmeticTypingFunctionality.type_unique.
Print Assumptions ArithmeticTypingFunctionality.grade_unique.

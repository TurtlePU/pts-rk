(** Auxiliary typing recovers its literal well-formed context inside EA.
    All strict-subject induction premises are discharged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingContextSyntax ArithmeticTypingContextSteps.
Module ArithmeticTypingContext.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticTypingContextSyntax.ArithmeticTypingContextSyntax ArithmeticTypingContextSteps.ArithmeticTypingContextSteps.
Definition point_step G V R m T k D t A (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) Typing [k;D;t;A])) : derives G (fact T (Succ V) Wf [k;D]).
Proof.
  eapply cases;[|exact HM|exact HF].
  split;[exact (leaf_step G false V R m T (Succ V) k D t A)|].
  split;[exact (leaf_step G true V R m T (Succ V) k D t A)|].
  split;[exact (node_step G PiNode V R m T k D t A HP)|].
  split;[exact (node_step G LamNode V R m T k D t A HP)|].
  split;[exact (node_step G AppNode V R m T k D t A HP)|exact tt].
Defined.
Definition at_step G V R m T t (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) t)) : derives G (at_code V T (Succ V) t).
Proof.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
  eapply point_step;[relax Hmodel|relax Hprior|apply here].
Defined.
Definition all_contexts G V R m T (HM:derives G (model V R m T (Succ V))) :
  derives G (All (property V T (Succ V))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T (Succ V))) end.
  apply here.
Defined.
Definition typing_context G V R m T k D t A (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) Typing [k;D;t;A])) : derives G (fact T (Succ V) Wf [k;D]).
Proof. pose proof (all_elim G _ t (all_contexts G V R m T HM)) as H;rewrite property_inst in H;
  exact (use_at G V T t k D A H HF). Defined.
End ArithmeticTypingContext.
Print Assumptions ArithmeticTypingContext.all_contexts.
Print Assumptions ArithmeticTypingContext.typing_context.

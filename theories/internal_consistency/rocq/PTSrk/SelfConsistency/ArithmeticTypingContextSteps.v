(** Each literal typing clause either contains its well-formed context or
    inherits it from typing of a strict source subterm. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticFactTransport ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticTypingLeafSteps ArithmeticTypingNodeSteps ArithmeticTypingContextSyntax.
Module ArithmeticTypingContextSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticTypingContextSyntax.ArithmeticTypingContextSyntax.
Definition leaf_step G variable V R m T n k D t A :
  branch (ArithmeticTypingLeafSteps.clause variable) G V R m T n (query Typing [k;D;t;A]) (fact T n Wf [k;D]).
Proof.
  set (r:=ArithmeticTypingLeafSteps.clause variable).
  set (j:=ArithmeticTypingLeafSteps.locals variable).
  unfold branch,r;rewrite ArithmeticTypingLeafSteps.local_size;fold r j;
    unfold raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C r R m T n (slot Typing) (ArithmeticTypingLeafSteps.arguments variable)
      [k;D;t;A] 0 (ArithmeticTypingLeafSteps.head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C r R m T n (slot Typing) (ArithmeticTypingLeafSteps.arguments variable)
      [k;D;t;A] 1 (ArithmeticTypingLeafSteps.head_exact variable) (here _ _)) as HD
  end.
  cbn [ArithmeticTypingLeafSteps.arguments nth] in Hscope,HD;
    unfold r in Hscope,HD;rewrite ArithmeticTypingLeafSteps.local_size in Hscope,HD;fold j in Hscope,HD.
  match goal with |-derives ?C _=>
    pose proof (recursive_premise C r R m T n (query Typing [k;D;t;A]) 0 (slot Wf) [Var 0;Var 1]
      ltac:(unfold r;destruct variable;cbn;lia) ltac:(unfold r;destruct variable;reflexivity) (here _ _)) as HF end.
  unfold r in HF;rewrite ArithmeticTypingLeafSteps.local_size in HF;fold j in HF.
  eapply transport;[|exact HF].
  split;[exact Hscope|split;[exact HD|exact tt]].
Defined.
Definition first_type q:=match q with PiNode=>unary TSort (Var 6)|LamNode=>unary TSort (Var 7)|AppNode=>binary TPi (Var 4) (Var 5) end.
Definition node_step G q V R m T k D t A (HP:derives G (before (property V T (Succ V)) t)) :
  branch (ArithmeticTypingNodeSteps.clause q) G V R m T (Succ V) (query Typing [k;D;t;A])
    (fact T (Succ V) Wf [k;D]).
Proof.
  set (r:=ArithmeticTypingNodeSteps.clause q).
  set (j:=ArithmeticTypingNodeSteps.locals q).
  pose proof (push j V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold branch,r;rewrite ArithmeticTypingNodeSteps.local_size;fold r j;
    unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C r R m T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [k;D;t;A] 0 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as Hscope;
    pose proof (argument C r R m T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [k;D;t;A] 1 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as HD;
    pose proof (argument C r R m T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [k;D;t;A] 2 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as HI
  end.
  cbn [ArithmeticTypingNodeSteps.arguments nth] in Hscope,HD,HI;
    unfold r in Hscope,HD,HI;rewrite ArithmeticTypingNodeSteps.local_size in Hscope,HD,HI;fold j in Hscope,HD,HI.
  match goal with |-derives ?C _=>
    pose proof (recursive_premise C r R m T (Succ V) (query Typing [k;D;t;A]) 0 (slot Typing)
      [Var 0;Var 1;Var 2;first_type q] ltac:(unfold r;destruct q;cbn;lia)
      ltac:(unfold r;destruct q;reflexivity) (here _ _)) as HF
  end.
  unfold r in HF;rewrite ArithmeticTypingNodeSteps.local_size in HF;fold j in HF.
  eapply transport;[|eapply use_at;[|exact HF];eapply prior_value;[apply under;exact Hprior|
    eapply right_equality;[exact HI|apply first_bound]]].
  split;[exact Hscope|split;[exact HD|exact tt]].
Defined.
End ArithmeticTypingContextSteps.
Print Assumptions ArithmeticTypingContextSteps.leaf_step.
Print Assumptions ArithmeticTypingContextSteps.node_step.

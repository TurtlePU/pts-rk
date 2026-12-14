(** Original Scope for the five auxiliary typing clauses. Both annotated
    children are retained, and every constructed child head fits the parent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticScopeConstructors ArithmeticModelCarrier ArithmeticFactTransport
  ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingLeafSteps ArithmeticTypingNodeSteps ArithmeticTypingContextSteps
  ArithmeticAuxiliaryScopeSyntax.
Module ArithmeticTypingScopeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticAuxiliaryScopeSyntax.ArithmeticAuxiliaryScopeSyntax.
Definition leaf_step G variable V B W R T U n D t A (HC:derives G (Le B W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HB:derives G (Le (invoke Scope [n;t]) W)) :
  branch (ArithmeticTypingLeafSteps.clause variable) G V R (Succ B) T (Succ V) (query Typing [n;D;t;A])
    (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  set (r:=ArithmeticTypingLeafSteps.clause variable);set (j:=ArithmeticTypingLeafSteps.locals variable).
  pose proof (push j V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (push j V G _ HR) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push j V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push j V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch,r;rewrite ArithmeticTypingLeafSteps.local_size;fold r j;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingLeafSteps.arguments variable)
      [n;D;t;A] 0 (ArithmeticTypingLeafSteps.head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingLeafSteps.arguments variable)
      [n;D;t;A] 2 (ArithmeticTypingLeafSteps.head_exact variable) (here _ _)) as HI;
    pose proof (external_premise C r R (Succ B) T (Succ V) (query Typing [n;D;t;A]) 0 Natural [Var 2;Var 3]
      ltac:(unfold r;destruct variable;cbn;lia) ltac:(unfold r;destruct variable;reflexivity) (here _ _)) as HF
  end.
  cbn [ArithmeticTypingLeafSteps.arguments nth] in Hscope,HI;unfold r in Hscope,HI,HF;
    rewrite ArithmeticTypingLeafSteps.local_size in Hscope,HI,HF;fold j in Hscope,HI,HF.
  eapply (transport _ _ _ _ [Var 0;unary (ArithmeticTypingLeafSteps.tag variable) (Var 2)]);
    [split;[exact Hscope|split;[exact HI|exact tt]]|].
  eapply (ArithmeticScopeConstructors.leaf _ variable);[apply under;exact Htarget| | |].
  - eapply ArithmeticModelCarrier.original_fact;[apply under;exact Hcapacity|apply under;exact Hsource|apply under;exact Htarget|exact HF].
  - destruct variable;[|apply eq_reflexivity].
    exact (and_left _ _ _ (tests _ typing_variable R (Succ B) T (Succ V) (query Typing [n;D;t;A]) (here _ _))).
  - eapply left_equality;[apply symmetry;apply call_two_equal;[exact Hscope|exact HI]|apply under;exact Hbound].
Defined.
Definition body_index q:=match q with PiNode=>2|LamNode=>5|AppNode=>1 end.
Definition body_context q:=match q with AppNode=>Var 1|_=>binary GExtend (Var 1) (Var 4) end.
Definition body_type q:=match q with PiNode=>unary TSort (Var 8)|LamNode=>Var 5|AppNode=>Var 4 end.
Definition node_step G q V B W R T U n D t A (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HP:derives G (before (property V W T U) t)) (HB:derives G (Le (invoke Scope [n;t]) W)) :
  branch (ArithmeticTypingNodeSteps.clause q) G V R (Succ B) T (Succ V) (query Typing [n;D;t;A])
    (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  set (r:=ArithmeticTypingNodeSteps.clause q);set (j:=ArithmeticTypingNodeSteps.locals q).
  pose proof (push j V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push j V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push j V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch,r;rewrite ArithmeticTypingNodeSteps.local_size;fold r j;unfold raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [n;D;t;A] 0 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as Hscope;
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [n;D;t;A] 2 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as HI;
    pose proof (recursive_premise C r R (Succ B) T (Succ V) (query Typing [n;D;t;A]) 0 (slot Typing)
      [Var 0;Var 1;Var 2;ArithmeticTypingContextSteps.first_type q] ltac:(unfold r;destruct q;cbn;lia)
      ltac:(unfold r;destruct q;reflexivity) (here _ _)) as HF;
    pose proof (recursive_premise C r R (Succ B) T (Succ V) (query Typing [n;D;t;A]) (body_index q) (slot Typing)
      [next q (Var 0);body_context q;Var 3;body_type q] ltac:(unfold r;destruct q;cbn;lia)
      ltac:(unfold r;destruct q;reflexivity) (here _ _)) as HK
  end.
  cbn [ArithmeticTypingNodeSteps.arguments nth] in Hscope,HI;unfold r in Hscope,HI,HF,HK;
    rewrite ArithmeticTypingNodeSteps.local_size in Hscope,HI,HF,HK;fold j in Hscope,HI,HF,HK.
  match goal with |-derives ?C _=>assert (Hroot:derives C (Le (invoke Scope [Var 0;binary (tag q) (Var 2) (Var 3)]) (up j W))) by
    (eapply left_equality;[apply symmetry;apply call_two_equal;[exact Hscope|exact HI]|apply under;exact Hbound]) end.
  eapply (transport _ _ _ _ [Var 0;binary (tag q) (Var 2) (Var 3)]);
    [split;[exact Hscope|split;[exact HI|exact tt]]|].
  eapply (ArithmeticScopeConstructors.node _ q);[apply under;exact Htarget| | |exact Hroot].
  - eapply (use_at _ TypedSubject);[eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]]|
      exact HF|eapply transitive;[apply first_call|exact Hroot]].
  - eapply (use_at _ TypedSubject);[eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]]|
      exact HK|eapply transitive;[apply second_call|exact Hroot]].
Defined.
End ArithmeticTypingScopeSteps.
Print Assumptions ArithmeticTypingScopeSteps.leaf_step.
Print Assumptions ArithmeticTypingScopeSteps.node_step.

(** Literal five-clause proof of typing normality. The already discharged
    lookup and readback inductions supply the variable and dependent cases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticNumericConstructors ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingLeafSteps ArithmeticTypingNodeSteps ArithmeticNormalLookup
  ArithmeticTypingNormalCarrier ArithmeticTypingNormalValues.
Module ArithmeticTypingNormalSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalLookupCarrier.ArithmeticNormalLookupCarrier ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingNormalCarrier.ArithmeticTypingNormalCarrier
  ArithmeticTypingNormalValues.ArithmeticTypingNormalValues.
Definition leaf_step G variable V B W Z R S T U n D t A
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HB:derives G (Le (invoke Scope [n;A]) W)) (HN:derives G (Le (both_head n A) Z)) :
  branch (ArithmeticTypingLeafSteps.clause variable) G V R (Succ B) T (Succ V) (query Typing [n;D;t;A])
    (fact U (Succ Z) Normal [n;A]).
Proof.
  set (r:=ArithmeticTypingLeafSteps.clause variable).
  set (j:=ArithmeticTypingLeafSteps.locals variable).
  pose proof (push j V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity;cbn [rename_term] in Hcapacity.
  pose proof (push j V G _ HZ) as Hnormalcapacity;unfold raise in Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite both_rename in Hnormalcapacity;cbn [rename_term] in Hnormalcapacity.
  pose proof (push j V G _ HR) as Hsmall;unfold raise in Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (push j V G _ HS) as Hlarge;unfold raise in Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (push j V G _ HT) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push j V G _ HU) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push j V G _ HB) as Hscopehead;unfold raise in Hscopehead;cbn [rename_formula] in Hscopehead;rewrite invoke_rename in Hscopehead;cbn [map] in Hscopehead.
  pose proof (push j V G _ HN) as Hnormalhead;unfold raise in Hnormalhead;cbn [rename_formula] in Hnormalhead;rewrite both_rename in Hnormalhead.
  unfold branch,r;rewrite ArithmeticTypingLeafSteps.local_size;fold r j;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingLeafSteps.arguments variable)
      [n;D;t;A] 0 (ArithmeticTypingLeafSteps.head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingLeafSteps.arguments variable)
      [n;D;t;A] 3 (ArithmeticTypingLeafSteps.head_exact variable) (here _ _)) as Houtput
  end.
  cbn [ArithmeticTypingLeafSteps.arguments nth] in Hscope,Houtput;
    unfold r in Hscope,Houtput;rewrite ArithmeticTypingLeafSteps.local_size in Hscope,Houtput;fold j in Hscope,Houtput.
  match goal with |-derives ?C _=>
    assert (Hscoped:derives C (Le (invoke Scope [Var 0;ArithmeticTypingLeafSteps.output variable]) (up j W))) by
      (eapply scope_equal;[exact Hscope|exact Houtput|apply under;exact Hscopehead]);
    assert (Hnormalbound:derives C (Le (both_head (Var 0) (ArithmeticTypingLeafSteps.output variable)) (up j Z))) by
      (eapply normal_equal;[exact Hscope|exact Houtput|apply under;exact Hnormalhead])
  end.
  eapply (transport _ _ _ _ [Var 0;ArithmeticTypingLeafSteps.output variable]);[split;[exact Hscope|split;[exact Houtput|exact tt]]|].
  destruct variable.
  - eapply ArithmeticNormalLookup.lookup_normal;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|
      apply under;exact Hsmall|apply under;exact Hlarge|apply under;exact Hsource|apply under;exact Hmodel| |].
    + match goal with |-derives ?C _=>exact (recursive_premise C typing_variable R (Succ B) T (Succ V)
        (query Typing [n;D;t;A]) 0 (slot Wf) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?C _=>exact (external_premise C typing_variable R (Succ B) T (Succ V)
        (query Typing [n;D;t;A]) 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply sort_normal;[apply under;exact Hlarge|apply under;exact Hmodel| |exact Hscoped|exact Hnormalbound].
    eapply ArithmeticNumericConstructors.zero;[apply under;exact Hlarge|].
    eapply natural_zero_bound;apply under;exact Hcapacity.
Defined.
Definition node_step G q V B W Z R S T U n D t A
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HB:derives G (Le (invoke Scope [n;A]) W)) (HN:derives G (Le (both_head n A) Z)) :
  branch (ArithmeticTypingNodeSteps.clause q) G V R (Succ B) T (Succ V) (query Typing [n;D;t;A])
    (fact U (Succ Z) Normal [n;A]).
Proof.
  set (r:=ArithmeticTypingNodeSteps.clause q).
  set (j:=ArithmeticTypingNodeSteps.locals q).
  pose proof (push j V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity;cbn [rename_term] in Hcapacity.
  pose proof (push j V G _ HZ) as Hnormalcapacity;unfold raise in Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite both_rename in Hnormalcapacity;cbn [rename_term] in Hnormalcapacity.
  pose proof (push j V G _ HR) as Hsmall;unfold raise in Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (push j V G _ HS) as Hlarge;unfold raise in Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (push j V G _ HT) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push j V G _ HU) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push j V G _ HB) as Hscopehead;unfold raise in Hscopehead;cbn [rename_formula] in Hscopehead;rewrite invoke_rename in Hscopehead;cbn [map] in Hscopehead.
  pose proof (push j V G _ HN) as Hnormalhead;unfold raise in Hnormalhead;cbn [rename_formula] in Hnormalhead;rewrite both_rename in Hnormalhead.
  unfold branch,r;rewrite ArithmeticTypingNodeSteps.local_size;fold r j;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [n;D;t;A] 0 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as Hscope;
    pose proof (argument C r R (Succ B) T (Succ V) (slot Typing) (ArithmeticTypingNodeSteps.arguments q)
      [n;D;t;A] 3 (ArithmeticTypingNodeSteps.head_exact q) (here _ _)) as Houtput
  end.
  cbn [ArithmeticTypingNodeSteps.arguments nth] in Hscope,Houtput;
    unfold r in Hscope,Houtput;rewrite ArithmeticTypingNodeSteps.local_size in Hscope,Houtput;fold j in Hscope,Houtput.
  match goal with |-derives ?C _=>
    assert (Hscoped:derives C (Le (invoke Scope [Var 0;ArithmeticTypingNodeSteps.output q]) (up j W))) by
      (eapply scope_equal;[exact Hscope|exact Houtput|apply under;exact Hscopehead]);
    assert (Hnormalbound:derives C (Le (both_head (Var 0) (ArithmeticTypingNodeSteps.output q)) (up j Z))) by
      (eapply normal_equal;[exact Hscope|exact Houtput|apply under;exact Hnormalhead])
  end.
  eapply (transport _ _ _ _ [Var 0;ArithmeticTypingNodeSteps.output q]);[split;[exact Hscope|split;[exact Houtput|exact tt]]|].
  destruct q.
  - eapply sort_normal;[apply under;exact Hlarge|apply under;exact Hmodel| |exact Hscoped|exact Hnormalbound].
    eapply ArithmeticModelCarrier.original_fact;[eapply original_bound;apply under;exact Hcapacity|
      apply under;exact Hsmall|apply under;exact Hlarge|].
    match goal with |-derives ?C _=>exact (external_premise C typing_product R (Succ B) T (Succ V)
      (query Typing [n;D;t;A]) 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply product_normal;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|
      apply under;exact Hsmall|apply under;exact Hlarge|apply under;exact Hsource|apply under;exact Hmodel| | |exact Hnormalbound].
    + match goal with |-derives ?C _=>exact (recursive_premise C typing_lambda R (Succ B) T (Succ V)
        (query Typing [n;D;t;A]) 1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?C _=>exact (recursive_premise C typing_lambda R (Succ B) T (Succ V)
        (query Typing [n;D;t;A]) 4 (slot Normal) [Succ (Var 0);Var 5] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply lift_aux;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|
      apply under;exact Hsmall|apply under;exact Hlarge|apply under;exact Hsource|apply under;exact Hmodel|].
    match goal with |-derives ?C _=>exact (recursive_premise C typing_application R (Succ B) T (Succ V)
      (query Typing [n;D;t;A]) 6 (slot Normal) [Var 0;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) end.
Defined.
End ArithmeticTypingNormalSteps.
Print Assumptions ArithmeticTypingNormalSteps.leaf_step.
Print Assumptions ArithmeticTypingNormalSteps.node_step.

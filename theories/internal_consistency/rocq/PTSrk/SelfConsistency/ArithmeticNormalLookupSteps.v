(** Well-formed contexts are empty or carry a normal declaration. Parent
    well-formedness comes from the proved typing-context deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticFactTransport ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticScopeCarrier ArithmeticNormalCallBounds
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingContext ArithmeticNormalLookupSyntax
  ArithmeticNormalLookupCarrier ArithmeticNormalLookupValues.
Module ArithmeticNormalLookupSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalLookupSyntax.ArithmeticNormalLookupSyntax ArithmeticNormalLookupCarrier.ArithmeticNormalLookupCarrier
  ArithmeticNormalLookupValues.ArithmeticNormalLookupValues.
Definition empty_step G V B Z R T U n D i u (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Lookup [D;i;u])) :
  branch wf_empty G V R (Succ B) T (Succ V) (query Wf [n;D]) (fact U (Succ Z) Normal [n;u]).
Proof.
  unfold branch;change (derives (matrix wf_empty R (Succ B) T (Succ V) (query Wf [n;D])::G)
    (raise 0 (fact U (Succ Z) Normal [n;u])));rewrite raise_zero;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C wf_empty R (Succ B) T (Succ V) (slot Wf)
    [Zero;atom GEmpty] [n;D] 1 eq_refl (here _ _)) as HE end.
  match type of HE with derives ?C _=>change (derives C (Eq (atom GEmpty) (up 0 D))) in HE end.
  unfold up in HE;cbn [Nat.add] in HE;rewrite term_identity in HE.
  eapply empty_lookup;[apply under;exact HR|].
  eapply transport;[|apply under;exact HF].
  split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition extension_step G V B W Z R S T U n D i u
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HN:derives G (Le n (Add V B))) (HP:derives G (before (property V B Z R T U) D))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Lookup [D;i;u])) :
  branch wf_extend G V R (Succ B) T (Succ V) (query Wf [n;D]) (fact U (Succ Z) Normal [n;u]).
Proof.
  pose proof (push 5 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity;cbn [rename_term] in Hcapacity.
  pose proof (push 5 V G _ HZ) as Hnormalcapacity;unfold raise in Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite both_rename in Hnormalcapacity;cbn [rename_term] in Hnormalcapacity.
  pose proof (push 5 V G _ HR) as Hsmall;unfold raise in Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (push 5 V G _ HS) as Hlarge;unfold raise in Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (push 5 V G _ HT) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push 5 V G _ HU) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 V G _ HN) as Hlength;unfold raise in Hlength;cbn [rename_formula rename_term] in Hlength.
  pose proof (push 5 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 5 V G _ HF) as Hlookup;unfold raise in Hlookup;rewrite ArithmeticCheckerFacts.fact_rename in Hlookup;cbn [map] in Hlookup.
  unfold branch;change (derives (matrix wf_extend R (Succ B) T (Succ V) (query Wf [n;D])::context 5 V G)
    (raise 5 (fact U (Succ Z) Normal [n;u])));unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C wf_extend R (Succ B) T (Succ V) (slot Wf)
      [Succ (Var 0);binary GExtend (Var 1) (Var 2)] [n;D] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C wf_extend R (Succ B) T (Succ V) (slot Wf)
      [Succ (Var 0);binary GExtend (Var 1) (Var 2)] [n;D] 1 eq_refl (here _ _)) as HD;
    pose proof (recursive_premise C wf_extend R (Succ B) T (Succ V) (query Wf [n;D]) 0 (slot Typing)
      [Var 0;Var 1;Var 2;unary TSort (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as Htyping;
    pose proof (recursive_premise C wf_extend R (Succ B) T (Succ V) (query Wf [n;D]) 1 (slot Normal)
      [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as Hnormal
  end.
  cbn [nth] in Hscope,HD.
  eapply transport;[|eapply extension_value;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|
    apply under;exact Hsmall|apply under;exact Hlarge|apply under;exact Hmodel| | | | |]].
  - split;[exact Hscope|split;[apply eq_reflexivity|exact tt]].
  - eapply left_equality;[apply symmetry;exact Hscope|apply under;exact Hlength].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HD|apply forget_successor,first_double]].
  - eapply ArithmeticTypingContext.typing_context;[apply under;exact Hsource|exact Htyping].
  - eapply lift_aux;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|
      apply under;exact Hsmall|apply under;exact Hlarge|apply under;exact Hsource|apply under;exact Hmodel|exact Hnormal].
  - eapply transport;[|apply under;exact Hlookup].
    split;[apply symmetry;exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticNormalLookupSteps.
Print Assumptions ArithmeticNormalLookupSteps.empty_step.
Print Assumptions ArithmeticNormalLookupSteps.extension_step.

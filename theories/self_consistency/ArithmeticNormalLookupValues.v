(** Normal lookup values in an extension use the actual zero/successor
    lookup clauses and their enclosing original Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases
  ArithmeticClauseArguments ArithmeticLookupCases ArithmeticFactTransport ArithmeticScopeCarrier ArithmeticNormalCallBounds
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalLookupSyntax ArithmeticNormalLookupCarrier
  ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticCallSyntax.
Module ArithmeticNormalLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticLookupCases.ArithmeticLookupCases ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalLookupSyntax.ArithmeticNormalLookupSyntax ArithmeticNormalLookupCarrier.ArithmeticNormalLookupCarrier
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition empty_branch G step B R i u : branch (clause step) G B R (Succ B) (invoke Lookup [atom GEmpty;i;u]) Bot.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C (clause step) R (Succ B) Lookup
    [binary GExtend (Var 0) (Var 1);index step;output step] [atom GEmpty;i;u] 0 (head_exact step) (here _ _)) as HE end.
  cbn [nth] in HE;unfold up,atom in HE;rewrite numeral_rename in HE.
  eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|exact HE].
Defined.
Definition empty_lookup G B R i u (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Lookup [atom GEmpty;i;u])) : derives G Bot.
Proof.
  eapply ArithmeticHornCases.checker;[|exact HR|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [clause false;clause true] G B R (Succ B) (invoke Lookup [atom GEmpty;i;u]) Bot).
  split;[apply empty_branch|split;[apply empty_branch|exact tt]].
Defined.
Definition extension_branch G step V B W Z R S T U n D a i u
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HU:derives G (model Z S (Succ W) U (Succ Z))) (HN:derives G (Le (Succ n) (Add V B)))
  (HP:derives G (at_code V B Z R T U D)) (HW:derives G (fact T (Succ V) Wf [n;D]))
  (HA:derives G (fact U (Succ Z) Normal [n;a])) :
  branch (clause step) G B R (Succ B) (invoke Lookup [binary GExtend D a;i;u]) (fact U (Succ Z) Normal [Succ n;u]).
Proof.
  set (j:=local_count (clause step)).
  pose proof (push j B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity;cbn [rename_term] in Hcapacity.
  pose proof (push j B G _ HZ) as Hnormalcapacity;unfold raise in Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite both_rename in Hnormalcapacity;cbn [rename_term] in Hnormalcapacity.
  pose proof (push j B G _ HR) as Hsmall;unfold raise in Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (push j B G _ HS) as Hlarge;unfold raise in Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (push j B G _ HU) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push j B G _ HN) as Hlength;unfold raise in Hlength;cbn [rename_formula rename_term] in Hlength.
  pose proof (push j B G _ HP) as Hprior;unfold raise in Hprior;rewrite at_rename in Hprior.
  pose proof (push j B G _ HW) as Hwf;unfold raise in Hwf;rewrite fact_rename in Hwf;cbn [map] in Hwf.
  pose proof (push j B G _ HA) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term];fold j.
  match goal with |-derives ?C _=>
    pose proof (details C step R (Succ B) D a i u (here _ _)) as HD;
    pose proof (shift_premise C step R (Succ B) (invoke Lookup [binary GExtend D a;i;u]) (here _ _)) as Hshift;
    assert (Hparent:derives C (fact (up j U) (Succ (up j Z)) Normal [up j n;source step]))
  end.
  { destruct step.
    - eapply use_at;[apply under;exact Hprior|apply under;exact Hwf|].
      eapply transport;[|exact (lookup_premise _ R (Succ B) (invoke Lookup [binary GExtend D a;i;u]) (here _ _))].
      split;[eapply and_left;exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
    - eapply transport;[|apply under;exact Hnormal].
      split;[apply eq_reflexivity|split;[apply symmetry;eapply and_left;eapply and_right;exact HD|exact tt]]. }
  eapply transport;[|eapply shift_normal;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|
    apply under;exact Hsmall|apply under;exact Hlarge|apply under;exact Hmodel|
    apply under;exact Hlength|exact Hparent|exact Hshift]].
  split;[apply eq_reflexivity|split;[eapply and_right;eapply and_right;eapply and_right;exact HD|exact tt]].
Defined.
Definition extension_value G V B W Z R S T U n D a i u
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HU:derives G (model Z S (Succ W) U (Succ Z))) (HN:derives G (Le (Succ n) (Add V B)))
  (HP:derives G (at_code V B Z R T U D)) (HW:derives G (fact T (Succ V) Wf [n;D]))
  (HA:derives G (fact U (Succ Z) Normal [n;a]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Lookup [binary GExtend D a;i;u])) :
  derives G (fact U (Succ Z) Normal [Succ n;u]).
Proof.
  eapply ArithmeticHornCases.checker;[|exact HR|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [clause false;clause true] G B R (Succ B) (invoke Lookup [binary GExtend D a;i;u]) (fact U (Succ Z) Normal [Succ n;u])).
  split;[exact (extension_branch G false V B W Z R S T U n D a i u HC HZ HR HS HU HN HP HW HA)|].
  split;[exact (extension_branch G true V B W Z R S T U n D a i u HC HZ HR HS HU HN HP HW HA)|exact tt].
Defined.
End ArithmeticNormalLookupValues.
Print Assumptions ArithmeticNormalLookupValues.empty_lookup.
Print Assumptions ArithmeticNormalLookupValues.extension_value.

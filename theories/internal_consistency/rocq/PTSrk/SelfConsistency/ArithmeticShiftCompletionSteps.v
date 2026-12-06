(** The literal original clauses construct the fourth insertion edge.
    Every new head is bounded; recursive bounds descend from the parent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticOperationLeaves
  ArithmeticShiftCompletionSyntax ArithmeticShiftConstructors ArithmeticShiftVariableCompletion ArithmeticShiftNodeCompletion.
Module ArithmeticShiftCompletionSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticOperationLeaves.ArithmeticOperationLeaves ArithmeticShiftCompletionSyntax.ArithmeticShiftCompletionSyntax.
Definition sort_step G W T j k t a b u
  (HM:derives G (model W T (Succ W))) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b]))
  (HB:derives G (Le (invoke Shift [Succ j;b;u]) W)) :
  branch shift_sort G W T (Succ W) (invoke Shift [j;t;a]) (fact T (Succ W) Shift [Succ j;b;u]).
Proof.
  pose proof (push 3 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HK) as Hcut.
  pose proof (push 3 W G _ H1) as HF1;unfold raise in HF1;rewrite fact_rename in HF1;cbn [map] in HF1.
  pose proof (push 3 W G _ H2) as HF2;unfold raise in HF2;rewrite fact_rename in HF2;cbn [map] in HF2.
  pose proof (push 3 W G _ H3) as HF3;unfold raise in HF3;rewrite fact_rename in HF3;cbn [map] in HF3.
  pose proof (push 3 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C shift_sort T (Succ W) Shift
      [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [j;t;a] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C shift_sort T (Succ W) Shift
      [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [j;t;a] 2 eq_refl (here _ _)) as HO;
    pose proof (premise C shift_sort T (Succ W) (invoke Shift [j;t;a]) 0 Natural [Var 1;Var 2]
      ltac:(cbn;lia) eq_refl (here _ _)) as Hnum;
    assert (HEu:derives C (Eq (up 3 u) (unary TSort (Var 1))));
    [|assert (HEb:derives C (Eq (up 3 b) (unary TSort (Var 1))))] end.
  - eapply shift_sort_value;[apply under;exact Hmodel|].
    eapply transport;[|apply under;exact HF2].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]].
  - eapply shift_sort_value;[apply under;exact Hmodel|].
    eapply transport;[|apply under;exact HF3].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - eapply (transport _ _ _ _ [Succ (up 3 j);unary TSort (Var 1);unary TSort (Var 1)]).
    + split;[apply eq_reflexivity|split;[apply symmetry;exact HEb|split;[apply symmetry;exact HEu|exact tt]]].
    + eapply (ArithmeticShiftConstructors.copy _ false);[apply under;exact Hmodel|exact Hnum|apply eq_reflexivity|].
      eapply (left_equality _ (invoke Shift [Succ (up 3 j);up 3 b;up 3 u]));[apply call_equal|apply under;exact Hbound].
      split;[apply eq_reflexivity|split;[exact HEb|split;[exact HEu|exact tt]]].
Defined.
Definition variable_step G c out W T j k t a b u
  (EH:head c=invoke Shift [Var 0;unary TVar (Var 1);out])
  (EN:nth 0 (premises c) Zero=invoke Natural [Var 1;Var 2]) (HL:0<length (premises c))
  (HM:derives G (model W T (Succ W))) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b]))
  (HB:derives G (Le (invoke Shift [Succ j;b;u]) W)) :
  branch c G W T (Succ W) (invoke Shift [j;t;a]) (fact T (Succ W) Shift [Succ j;b;u]).
Proof.
  pose proof (push (local_count c) W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count c) W G _ HK) as Hcut.
  pose proof (push (local_count c) W G _ H1) as HF1;unfold raise in HF1;rewrite fact_rename in HF1;cbn [map] in HF1.
  pose proof (push (local_count c) W G _ H2) as HF2;unfold raise in HF2;rewrite fact_rename in HF2;cbn [map] in HF2.
  pose proof (push (local_count c) W G _ H3) as HF3;unfold raise in HF3;rewrite fact_rename in HF3;cbn [map] in HF3.
  pose proof (push (local_count c) W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C c T (Succ W) Shift [Var 0;unary TVar (Var 1);out] [j;t;a] 1 EH (here _ _)) as HI;
    pose proof (premise C c T (Succ W) (invoke Shift [j;t;a]) 0 Natural [Var 1;Var 2] HL EN (here _ _)) as Hnum
  end.
  eapply ArithmeticShiftVariableCompletion.variable_complete;
    [apply under;exact Hmodel|apply under;exact Hcut|exact Hnum| |apply under;exact HF2| |apply under;exact Hbound].
  - eapply transport;[|apply under;exact HF1].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|apply under;exact HF3].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition node_step G q W T j k t a b u
  (HP:derives G (before (property W T (Succ W)) t))
  (HM:derives G (model W T (Succ W))) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b]))
  (HB:derives G (Le (invoke Shift [Succ j;b;u]) W)) :
  branch (clause q) G W T (Succ W) (invoke Shift [j;t;a]) (fact T (Succ W) Shift [Succ j;b;u]).
Proof.
  pose proof (push 5 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HK) as Hcut.
  pose proof (push 5 W G _ H1) as HF1;unfold raise in HF1;rewrite fact_rename in HF1;cbn [map] in HF1.
  pose proof (push 5 W G _ H2) as HF2;unfold raise in HF2;rewrite fact_rename in HF2;cbn [map] in HF2.
  pose proof (push 5 W G _ H3) as HF3;unfold raise in HF3;rewrite fact_rename in HF3;cbn [map] in HF3.
  pose proof (push 5 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  pose proof (push 5 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>pose proof (argument C (clause q) T (Succ W) Shift
    [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
    [j;t;a] 1 (head_exact q) (here _ _)) as HI end.
  rewrite local_size in HI;cbn [nth] in HI.
  eapply ArithmeticShiftNodeCompletion.node_complete;
    [apply under;exact Hmodel|apply under;exact Hcut| | | |apply under;exact HF2| |apply under;exact Hbound].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]].
  - eapply transport;[|apply under;exact HF1].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|apply under;exact HF3].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticShiftCompletionSteps.
Print Assumptions ArithmeticShiftCompletionSteps.sort_step.
Print Assumptions ArithmeticShiftCompletionSteps.variable_step.
Print Assumptions ArithmeticShiftCompletionSteps.node_step.

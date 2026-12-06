(** Literal Shift clauses close ordered insertion squares. Source-code
    induction is used only for strict children, retaining both annotations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticOperationLeaves
  ArithmeticShiftSquareSyntax ArithmeticShiftVariableSquare ArithmeticShiftNodeSquare.
Module ArithmeticShiftSquareSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticOperationLeaves.ArithmeticOperationLeaves ArithmeticShiftSquareSyntax.ArithmeticShiftSquareSyntax.
Definition sort_chain G W T j k a x u (HM:derives G (model W T (Succ W)))
  (H1:derives G (fact T (Succ W) Shift [j;unary TSort a;x]))
  (H2:derives G (fact T (Succ W) Shift [k;x;u])) : derives G (Eq u (unary TSort a)).
Proof.
  pose proof (shift_sort_value G W T (Succ W) j a x HM H1) as HE.
  eapply shift_sort_value;[exact HM|].
  eapply transport;[|exact H2];split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition sort_step G W T j k t a b u v
  (HM:derives G (model W T (Succ W))) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b])) (H4:derives G (fact T (Succ W) Shift [Succ j;b;v])) :
  branch shift_sort G W T (Succ W) (invoke Shift [j;t;a]) (Eq u v).
Proof.
  pose proof (push 3 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HK) as Hcut.
  pose proof (push 3 W G _ H1) as HF1;unfold raise in HF1;rewrite fact_rename in HF1;cbn [map] in HF1.
  pose proof (push 3 W G _ H2) as HF2;unfold raise in HF2;rewrite fact_rename in HF2;cbn [map] in HF2.
  pose proof (push 3 W G _ H3) as HF3;unfold raise in HF3;rewrite fact_rename in HF3;cbn [map] in HF3.
  pose proof (push 3 W G _ H4) as HF4;unfold raise in HF4;rewrite fact_rename in HF4;cbn [map] in HF4.
  unfold branch.
  match goal with |-derives ?C _=>pose proof (argument C shift_sort T (Succ W) Shift
    [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [j;t;a] 1 eq_refl (here _ _)) as HI end.
  eapply transitivity.
  - eapply sort_chain;[apply under;exact Hmodel| |apply under;exact HF2].
    eapply transport;[|apply under;exact HF1].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - apply symmetry;eapply sort_chain;[apply under;exact Hmodel| |apply under;exact HF4].
    eapply transport;[|apply under;exact HF3].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition variable_step G c out W T j k t a b u v
  (EH:head c=invoke Shift [Var 0;unary TVar (Var 1);out])
  (EN:nth 0 (premises c) Zero=invoke Natural [Var 1;Var 2]) (HL:0<length (premises c))
  (HM:derives G (model W T (Succ W))) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b])) (H4:derives G (fact T (Succ W) Shift [Succ j;b;v])) :
  branch c G W T (Succ W) (invoke Shift [j;t;a]) (Eq u v).
Proof.
  pose proof (push (local_count c) W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count c) W G _ HK) as Hcut.
  pose proof (push (local_count c) W G _ H1) as HF1;unfold raise in HF1;rewrite fact_rename in HF1;cbn [map] in HF1.
  pose proof (push (local_count c) W G _ H2) as HF2;unfold raise in HF2;rewrite fact_rename in HF2;cbn [map] in HF2.
  pose proof (push (local_count c) W G _ H3) as HF3;unfold raise in HF3;rewrite fact_rename in HF3;cbn [map] in HF3.
  pose proof (push (local_count c) W G _ H4) as HF4;unfold raise in HF4;rewrite fact_rename in HF4;cbn [map] in HF4.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C c T (Succ W) Shift [Var 0;unary TVar (Var 1);out] [j;t;a] 1 EH (here _ _)) as HI;
    pose proof (premise C c T (Succ W) (invoke Shift [j;t;a]) 0 Natural [Var 1;Var 2] HL EN (here _ _)) as Hnum
  end.
  eapply ArithmeticShiftVariableSquare.variable_square;
    [apply under;exact Hmodel|apply under;exact Hcut|exact Hnum| |apply under;exact HF2| |apply under;exact HF4].
  - eapply transport;[|apply under;exact HF1].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|apply under;exact HF3].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition node_step G q W T j k t a b u v
  (HP:derives G (before (property W T (Succ W)) t))
  (HM:derives G (model W T (Succ W))) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b])) (H4:derives G (fact T (Succ W) Shift [Succ j;b;v])) :
  branch (clause q) G W T (Succ W) (invoke Shift [j;t;a]) (Eq u v).
Proof.
  pose proof (push 5 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HK) as Hcut.
  pose proof (push 5 W G _ H1) as HF1;unfold raise in HF1;rewrite fact_rename in HF1;cbn [map] in HF1.
  pose proof (push 5 W G _ H2) as HF2;unfold raise in HF2;rewrite fact_rename in HF2;cbn [map] in HF2.
  pose proof (push 5 W G _ H3) as HF3;unfold raise in HF3;rewrite fact_rename in HF3;cbn [map] in HF3.
  pose proof (push 5 W G _ H4) as HF4;unfold raise in HF4;rewrite fact_rename in HF4;cbn [map] in HF4.
  pose proof (push 5 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold branch;rewrite local_size.
  match goal with |-derives ?C _=>pose proof (argument C (clause q) T (Succ W) Shift
    [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
    [j;t;a] 1 (head_exact q) (here _ _)) as HI end.
  rewrite local_size in HI;cbn [nth] in HI.
  eapply ArithmeticShiftNodeSquare.node_square;
    [apply under;exact Hmodel|apply under;exact Hcut| | | |apply under;exact HF2| |apply under;exact HF4].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]].
  - eapply transport;[|apply under;exact HF1].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|apply under;exact HF3].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticShiftSquareSteps.
Print Assumptions ArithmeticShiftSquareSteps.sort_step.
Print Assumptions ArithmeticShiftSquareSteps.variable_step.
Print Assumptions ArithmeticShiftSquareSteps.node_step.

(** The ORIGINAL Shift clauses induce the actual numerical index-insertion
    relation. Both index values are read from guarded Natural facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticFactTransport
  ArithmeticHornProofs ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticConstructorInversion
  ArithmeticShiftVariable ArithmeticNaturalFunctionality ArithmeticIndexBump.
Module ArithmeticShiftIndex.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticShiftVariable.ArithmeticShiftVariable
  ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality ArithmeticIndexBump.ArithmeticIndexBump.
Definition clause (above:bool):=if above then shift_above else shift_below.
Definition locals (above:bool):=if above then 4 else 3.
Definition output (above:bool):=if above then Var 3 else Var 1.
Definition value (above:bool) i:=if above then Succ i else i.
Lemma local_size above : local_count (clause above)=locals above.
Proof. destruct above;reflexivity. Qed.
Lemma value_rename above i f : rename_term f (value above i)=value above (rename_term f i).
Proof. destruct above;reflexivity. Qed.
Definition branch_action G above W T k a i b j (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (fact T (Succ W) Natural [b;j])) :
  branch (clause above) G W T (Succ W) (invoke Shift [k;unary TVar a;unary TVar b]) (bump k i j).
Proof.
  set (l:=locals above).
  pose proof (push l W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push l W G _ HA) as Hinput;unfold raise in Hinput;rewrite fact_rename in Hinput;cbn [map] in Hinput.
  pose proof (push l W G _ HB) as Houtput;unfold raise in Houtput;rewrite fact_rename in Houtput;cbn [map] in Houtput.
  unfold branch;rewrite local_size;fold l;unfold raise;rewrite bump_rename.
  match goal with |-derives ?C _=>
    pose proof (variable_input C (clause above) T W (unary TVar (output above)) k a i (unary TVar b)
      ltac:(destruct above;reflexivity) ltac:(destruct above;cbn;lia) ltac:(destruct above;reflexivity)
      ltac:(rewrite local_size;fold l;apply under;exact Hmodel)
      ltac:(rewrite local_size;fold l;apply under;exact Hinput) (here _ _)) as Hvalues;
    pose proof (argument C (clause above) T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (output above)] [k;unary TVar a;unary TVar b]
      2 ltac:(destruct above;reflexivity) (here _ _)) as HO;
    assert (HN:derives C (fact (up l T) (Succ (up l W)) Natural [output above;value above (Var 2)])) by
      (destruct above;[exact (premise _ shift_above T (Succ W) (invoke Shift [k;unary TVar a;unary TVar b])
        1 Natural _ ltac:(cbn;lia) eq_refl (here _ _))|
        exact (premise _ shift_below T (Succ W) (invoke Shift [k;unary TVar a;unary TVar b])
        0 Natural _ ltac:(cbn;lia) eq_refl (here _ _))])
  end.
  rewrite local_size in Hvalues,HO;fold l in Hvalues,HO;cbn [nth] in HO.
  unfold up in HO;rewrite unary_rename in HO.
  match goal with |-derives ?C _=>assert (HE:derives C (Eq (value above (Var 2)) (up l j)));
    [|assert (HV:derives C (Eq (up l j) (value above (up l i))))] end.
  - eapply natural_unique;[apply under;exact Hmodel| |apply under;exact Houtput].
    eapply transport;[|exact HN];split;[eapply unary_injective;exact HO|split;[apply eq_reflexivity|exact tt]].
  - eapply ArithmeticEquality.transitivity;[apply symmetry;exact HE|].
    destruct above;[apply successor|];eapply and_right;exact Hvalues.
  - destruct above;[apply or_right|apply or_left];apply and_intro;try exact HV.
    + eapply right_equality;[eapply and_right;exact Hvalues|].
      eapply left_equality;[eapply and_left;exact Hvalues|].
      exact (and_left _ _ _ (tests _ shift_above T (Succ W)
        (invoke Shift [k;unary TVar a;unary TVar b]) (here _ _))).
    + eapply right_equality;[eapply and_left;exact Hvalues|].
      eapply left_equality;[apply successor;eapply and_right;exact Hvalues|].
      exact (and_left _ _ _ (tests _ shift_below T (Succ W)
        (invoke Shift [k;unary TVar a;unary TVar b]) (here _ _))).
Defined.
Definition index_action G W T k a i b j (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (fact T (Succ W) Natural [b;j]))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;unary TVar b])) : derives G (bump k i j).
Proof.
  eapply run;[|exact (shift_invert G TVar W T (Succ W) k a (unary TVar b) HM HF)].
  split;[exact (branch_action G false W T k a i b j HM HA HB)|].
  split;[exact (branch_action G true W T k a i b j HM HA HB)|exact tt].
Defined.
End ArithmeticShiftIndex.
Print Assumptions ArithmeticShiftIndex.index_action.

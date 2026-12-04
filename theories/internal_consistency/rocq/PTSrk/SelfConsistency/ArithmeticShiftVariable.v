(** Literal variable shift laws. The comparison uses actual Natural facts,
    whose functionality and encoding injectivity have been proved in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallArguments ArithmeticCallCongruence ArithmeticTreeDeductions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity.
Module ArithmeticShiftVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality.
Definition variable_input G c T W o k a i u
  (EH:ArithmeticHornProofs.ArithmeticHornProofs.head c=invoke Shift [Var 0;unary TVar (Var 1);o])
  (HP:0<List.length (ArithmeticHornProofs.ArithmeticHornProofs.premises c))
  (EP:nth 0 (ArithmeticHornProofs.ArithmeticHornProofs.premises c) Zero=invoke Natural [Var 1;Var 2])
  (HL:derives G (model (up (local_count c) W) (up (local_count c) T) (Succ (up (local_count c) W))))
  (HN:derives G (fact (up (local_count c) T) (Succ (up (local_count c) W)) Natural [up (local_count c) a;up (local_count c) i]))
  (HC:derives G (matrix c T (Succ W) (invoke Shift [k;unary TVar a;u]))) :
  derives G (And (Eq (Var 0) (up (local_count c) k)) (Eq (Var 2) (up (local_count c) i))).
Proof.
  pose proof (argument G c T (Succ W) Shift [Var 0;unary TVar (Var 1);o] [k;unary TVar a;u] 1 EH HC) as HA.
  cbn [nth] in HA;unfold up in HA;rewrite ArithmeticArgumentPruning.unary_rename in HA.
  pose proof (premise G c T (Succ W) (invoke Shift [k;unary TVar a;u]) 0 Natural [Var 1;Var 2] HP EP HC) as HF.
  assert (HK:derives G (fact (up (local_count c) T) (Succ (up (local_count c) W)) Natural [up (local_count c) a;Var 2])).
  { eapply two_equal;[eapply unary_injective;exact HA|apply eq_reflexivity|exact HF]. }
  apply and_intro.
  - exact (argument G c T (Succ W) Shift [Var 0;unary TVar (Var 1);o] [k;unary TVar a;u] 0 EH HC).
  - eapply natural_unique;[exact HL|exact HK|exact HN].
Defined.
Definition above_rejects_below G W T k a i u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (Le (Succ i) k)) :
  branch shift_above G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (Eq u (unary TVar a)).
Proof.
  unfold branch;apply false_elim.
  pose proof (push 4 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 4 W G _ HN) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  pose proof (push 4 W G _ HB) as Hbelow.
  match goal with |-derives ?C _ =>
    pose proof (argument C shift_above T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;unary TVar a;u] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C shift_above T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;unary TVar a;u] 1 eq_refl (here _ _)) as HA;
    pose proof (premise C shift_above T (Succ W) (invoke Shift [k;unary TVar a;u])
      0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as Hinput
  end.
  match type of HK with derives ?C _=>change (derives C (Eq (Var 0) (up 4 k))) in HK end.
  match type of HA with derives ?C _=>change (derives C (Eq (unary TVar (Var 1)) (up 4 (unary TVar a)))) in HA end.
  unfold up in HA;rewrite ArithmeticArgumentPruning.unary_rename in HA.
  match goal with |-derives ?C _ =>assert (Hcode:derives C (Eq (Var 1) (up 4 a)))
    by (eapply unary_injective;exact HA) end.
  match goal with |-derives ?C _ =>assert (HF:derives C (fact (up 4 T) (Succ (up 4 W)) Natural [up 4 a;Var 2]))
    by (eapply two_equal;[exact Hcode|apply eq_reflexivity|exact Hinput]) end.
  match goal with |-derives ?C _ =>assert (HE:derives C (Eq (Var 2) (up 4 i)))
    by (eapply natural_unique;[apply under;exact HM|exact HF|apply under;exact Hnum]) end.
  match goal with |-derives ?C _ =>assert (HG:derives C (Le (Var 0) (Var 2)))
    by (exact (and_left _ _ _ (tests C shift_above T (Succ W) (invoke Shift [k;unary TVar a;u]) (here _ _)))) end.
  match goal with |-derives ?C _ =>assert (Habove:derives C (Le (up 4 k) (up 4 i)))
    by (eapply right_equality;[exact HE|eapply left_equality;[exact HK|exact HG]]) end.
  eapply imp_elim;[apply successor_impossible|].
  eapply ArithmeticOrderDeductions.transitive;[apply under;exact Hbelow|exact Habove].
Defined.
Definition shift_below_value G W T k a i u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (Le (Succ i) k))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) : derives G (Eq u (unary TVar a)).
Proof.
  eapply run;[|exact (shift_invert G TVar W T (Succ W) k a u HL HF)].
  change (branches [shift_below;shift_above] G W T (Succ W)
    (invoke Shift [k;unary TVar a;u]) (Eq u (unary TVar a))).
  split;[|split;[exact (above_rejects_below G W T k a i u HL HN HB)|exact tt]].
  exact (copy_branch shift_below G W T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 1)]
    [k;unary TVar a;u] 2 1 eq_refl eq_refl).
Defined.
Definition below_rejects_above G W T k a i b u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (Le k i)) :
  branch shift_below G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (Eq u (unary TVar b)).
Proof.
  unfold branch;apply false_elim.
  pose proof (push 3 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 3 W G _ HN) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  pose proof (push 3 W G _ HB) as Habove.
  match goal with |-derives ?C _=>assert (HI:derives C
    (And (Eq (Var 0) (up 3 k)) (Eq (Var 2) (up 3 i)))) end.
  { eapply (variable_input _ shift_below T W (unary TVar (Var 1)) k a i u);
      [reflexivity|cbn;lia|reflexivity|apply under;exact HM|apply under;exact Hnum|apply here]. }
  match goal with |-derives ?C _=>assert (HG:derives C (Le (Succ (Var 2)) (Var 0)))
    by (exact (and_left _ _ _ (tests C shift_below T (Succ W) (invoke Shift [k;unary TVar a;u]) (here _ _)))) end.
  match goal with |-derives ?C _=>assert (Hbelow:derives C (Le (Succ (up 3 i)) (up 3 k))) end.
  { eapply right_equality;[eapply and_left;exact HI|].
    eapply left_equality;[apply successor;eapply and_right;exact HI|exact HG]. }
  eapply imp_elim;[apply successor_impossible|].
  eapply ArithmeticOrderDeductions.transitive;[exact Hbelow|apply under;exact Habove].
Defined.
Definition above_output G W T k a i b u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i]))
  (HS:derives G (fact T (Succ W) Natural [b;Succ i])) :
  branch shift_above G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (Eq u (unary TVar b)).
Proof.
  unfold branch.
  change (derives (matrix shift_above T (Succ W) (invoke Shift [k;unary TVar a;u])::context 4 W G)
    (Eq (up 4 u) (up 4 (unary TVar b)))).
  pose proof (push 4 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 4 W G _ HN) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  pose proof (push 4 W G _ HS) as Hsucc;unfold raise in Hsucc;rewrite fact_rename in Hsucc;cbn [map] in Hsucc.
  match goal with |-derives ?C _=>assert (HI:derives C
    (And (Eq (Var 0) (up 4 k)) (Eq (Var 2) (up 4 i)))) end.
  { eapply (variable_input _ shift_above T W (unary TVar (Var 3)) k a i u);
      [reflexivity|cbn;lia|reflexivity|apply under;exact HM|apply under;exact Hnum|apply here]. }
  match goal with |-derives ?C _=>
    pose proof (premise C shift_above T (Succ W) (invoke Shift [k;unary TVar a;u])
      1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as Houtput;
    pose proof (argument C shift_above T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;unary TVar a;u] 2 eq_refl (here _ _)) as HE
  end.
  match goal with |-derives ?C _=>assert (HF:derives C (fact (up 4 T) (Succ (up 4 W)) Natural [Var 3;Succ (up 4 i)]))
    by (eapply two_equal;[apply eq_reflexivity|apply successor;eapply and_right;exact HI|exact Houtput]) end.
  match goal with |-derives ?C _=>assert (HC:derives C (Eq (Var 3) (up 4 b)))
    by (eapply ArithmeticNaturalInjectivity.natural_injective;[apply under;exact HM|exact HF|apply under;exact Hsucc]) end.
  eapply ArithmeticEquality.transitivity;[apply symmetry;exact HE|].
  unfold up;rewrite ArithmeticArgumentPruning.unary_rename.
  unfold unary;apply pair_equal;[apply eq_reflexivity|exact HC].
Defined.
Definition shift_above_value G W T k a i b u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HS:derives G (fact T (Succ W) Natural [b;Succ i]))
  (HB:derives G (Le k i)) (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) :
  derives G (Eq u (unary TVar b)).
Proof.
  eapply run;[|exact (shift_invert G TVar W T (Succ W) k a u HL HF)].
  change (branches [shift_below;shift_above] G W T (Succ W)
    (invoke Shift [k;unary TVar a;u]) (Eq u (unary TVar b))).
  split;[exact (below_rejects_above G W T k a i b u HL HN HB)|].
  split;[exact (above_output G W T k a i b u HL HN HS)|exact tt].
Defined.
End ArithmeticShiftVariable.
Print Assumptions ArithmeticShiftVariable.shift_below_value.
Print Assumptions ArithmeticShiftVariable.shift_above_value.

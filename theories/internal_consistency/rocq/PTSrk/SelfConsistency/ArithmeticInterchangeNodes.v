(** Eliminate the literal bounded output views before applying the binary
    interchange step. No decoded syntax or native operation table is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView
  ArithmeticInterchangeCarrier ArithmeticInterchangeSyntax ArithmeticInterchangeNodeValues.
Module ArithmeticInterchangeNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticInterchangeSyntax.ArithmeticInterchangeSyntax.
Definition with_target G q B S W T j k u v a b s x h y c d ub e f aa bb
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HA:derives G (at_code B S (Succ B) T (Succ W) a)) (HB:derives G (at_code B S (Succ B) T (Succ W) b)) (SP:derives G (ArithmeticSubstitutionNodeView.point q S (Succ B) j u a b s c d ub)) (LP:derives G (ArithmeticShiftNodeView.point q S (Succ B) k c d x e f)) (IP:derives G (ArithmeticShiftNodeView.point q S (Succ B) (Succ k) a b h aa bb)) (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  assert (HF:derives G (fact S (Succ B) Substitute [j;v;binary (tag q) aa bb;y])).
  { eapply transport;[|exact HY].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact IP|split;[apply eq_reflexivity|exact tt]]]]. }
  pose proof (ArithmeticSubstitutionNodeView.node_view G q B S j v aa bb y MS HF) as Hview.
  pose proof (push 3 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 3 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 3 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push 3 B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 3 B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map] in PHV.
  pose proof (push 3 B G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
  pose proof (push 3 B G _ HB) as PHB;unfold raise in PHB;rewrite at_rename in PHB.
  pose proof (push 3 B G _ SP) as PSP;unfold raise in PSP;rewrite ArithmeticSubstitutionNodeView.point_rename in PSP.
  pose proof (push 3 B G _ LP) as PLP;unfold raise in PLP;rewrite ArithmeticShiftNodeView.point_rename in PLP.
  pose proof (push 3 B G _ IP) as PIP;unfold raise in PIP;rewrite ArithmeticShiftNodeView.point_rename in PIP;cbn [rename_term] in PIP.
  unfold ArithmeticSubstitutionNodeView.result in Hview;eapply eliminate;[|exact Hview].
  eapply ArithmeticInterchangeNodeValues.values_equal;[apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|apply under;exact PHK|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply under;exact PSP|apply under;exact PLP|apply under;exact PIP|apply here].
Defined.
Definition with_input G q B S W T j k u v a b s x h y c d ub e f
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HA:derives G (at_code B S (Succ B) T (Succ W) a)) (HB:derives G (at_code B S (Succ B) T (Succ W) b)) (SP:derives G (ArithmeticSubstitutionNodeView.point q S (Succ B) j u a b s c d ub)) (LP:derives G (ArithmeticShiftNodeView.point q S (Succ B) k c d x e f)) (HH:derives G (fact S (Succ B) Shift [Succ k;binary (tag q) a b;h])) (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G q B S (Succ k) a b h MS HH) as Hview.
  pose proof (push 2 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 2 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 2 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push 2 B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map] in PHV.
  pose proof (push 2 B G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
  pose proof (push 2 B G _ HB) as PHB;unfold raise in PHB;rewrite at_rename in PHB.
  pose proof (push 2 B G _ SP) as PSP;unfold raise in PSP;rewrite ArithmeticSubstitutionNodeView.point_rename in PSP.
  pose proof (push 2 B G _ LP) as PLP;unfold raise in PLP;rewrite ArithmeticShiftNodeView.point_rename in PLP.
  pose proof (push 2 B G _ HY) as PHY;unfold raise in PHY;rewrite fact_rename in PHY;cbn [map] in PHY.
  unfold ArithmeticShiftNodeView.result in Hview;eapply eliminate;[|exact Hview].
  eapply with_target;[apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|apply under;exact PHK|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply under;exact PSP|apply under;exact PLP|apply here|apply under;exact PHY].
Defined.
Definition with_output G q B S W T j k u v a b s x h y c d ub
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HA:derives G (at_code B S (Succ B) T (Succ W) a)) (HB:derives G (at_code B S (Succ B) T (Succ W) b)) (SP:derives G (ArithmeticSubstitutionNodeView.point q S (Succ B) j u a b s c d ub)) (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HH:derives G (fact S (Succ B) Shift [Succ k;binary (tag q) a b;h])) (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  assert (HF:derives G (fact S (Succ B) Shift [k;binary (tag q) c d;x])).
  { eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[eapply and_left;exact SP|split;[apply eq_reflexivity|exact tt]]]. }
  pose proof (ArithmeticShiftNodeView.node_view G q B S k c d x MS HF) as Hview.
  pose proof (push 2 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 2 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 2 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push 2 B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map] in PHV.
  pose proof (push 2 B G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
  pose proof (push 2 B G _ HB) as PHB;unfold raise in PHB;rewrite at_rename in PHB.
  pose proof (push 2 B G _ SP) as PSP;unfold raise in PSP;rewrite ArithmeticSubstitutionNodeView.point_rename in PSP.
  pose proof (push 2 B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH;rewrite binary_rename in PHH.
  pose proof (push 2 B G _ HY) as PHY;unfold raise in PHY;rewrite fact_rename in PHY;cbn [map] in PHY.
  unfold ArithmeticShiftNodeView.result in Hview;eapply eliminate;[|exact Hview].
  eapply with_input;[apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|apply under;exact PHK|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply under;exact PSP|apply here|apply under;exact PHH|apply under;exact PHY].
Defined.
Definition node_square G q B S W T j k u v a b s x h y
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HA:derives G (at_code B S (Succ B) T (Succ W) a)) (HB:derives G (at_code B S (Succ B) T (Succ W) b)) (HS:derives G (fact S (Succ B) Substitute [j;u;binary (tag q) a b;s])) (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HH:derives G (fact S (Succ B) Shift [Succ k;binary (tag q) a b;h])) (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticSubstitutionNodeView.node_view G q B S j u a b s MS HS) as Hview.
  pose proof (push 3 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 3 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 3 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push 3 B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 3 B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map] in PHV.
  pose proof (push 3 B G _ HA) as PHA;unfold raise in PHA;rewrite at_rename in PHA.
  pose proof (push 3 B G _ HB) as PHB;unfold raise in PHB;rewrite at_rename in PHB.
  pose proof (push 3 B G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map] in PHX.
  pose proof (push 3 B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH;rewrite binary_rename in PHH.
  pose proof (push 3 B G _ HY) as PHY;unfold raise in PHY;rewrite fact_rename in PHY;cbn [map] in PHY.
  unfold ArithmeticSubstitutionNodeView.result in Hview;eapply eliminate;[|exact Hview].
  eapply with_output;[apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|apply under;exact PHK|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply here|apply under;exact PHX|apply under;exact PHH|apply under;exact PHY].
Defined.
End ArithmeticInterchangeNodes.
Print Assumptions ArithmeticInterchangeNodes.node_square.

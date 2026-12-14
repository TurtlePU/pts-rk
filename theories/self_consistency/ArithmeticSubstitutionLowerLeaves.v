(** Actual inserted variable views discharge each original substitution leaf. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOperationLeaves ArithmeticShiftFunctionality ArithmeticSubstitutionVariableValues
 ArithmeticShiftIndexViewSyntax ArithmeticShiftIndexView ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionLowerValues.
Module ArithmeticSubstitutionLowerLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticShiftIndexViewSyntax.ArithmeticShiftIndexViewSyntax.
Definition sort G W T j k u v a i s x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;i])) (HC:derives G (fact T (Succ W) Code [v]))
 (HS:derives G (fact T (Succ W) Substitute [j;u;unary TSort a;s]))
 (HX:derives G (fact T (Succ W) Shift [k;s;x])) (HH:derives G (fact T (Succ W) Shift [k;unary TSort a;h]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (ArithmeticOperationLeaves.substitution_sort_value G W T (Succ W) j u a s HM HS) as ES.
 pose proof (ArithmeticOperationLeaves.shift_sort_value G W T (Succ W) k a h HM HH) as EH.
 assert (EX:derives G (Eq x (unary TSort a))).
 { eapply ArithmeticOperationLeaves.shift_sort_value;[exact HM|].
   eapply transport;[|exact HX ]. split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]. }
 eapply ArithmeticSubstitutionTransportLeaves.values_transport;[exact EH|exact EX|].
 eapply (ArithmeticSubstitutionConstructors.copy _ false);[exact HM|exact HC|exact HN|apply eq_reflexivity|].
 exact (ArithmeticSubstitutionTransportLeaves.values_bound G W (Succ j) v h x _ _ EH EX HB).
Defined.
Definition below_view G W T j k v i h x
 (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W))
 (HK:derives G (Le (Succ i) j))
 (HE:derives G (Eq x h))
 (HP:derives G (result W T k i h)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (push 2 W G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite model_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite fact_rename in PHC;cbn [rename_term map] in PHC.
 pose proof (push 2 W G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 2 W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 2 W G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula] in PHE;cbn [rename_term map] in PHE.
 pose proof (push 2 W G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite result_rename in PHP;cbn [rename_term map] in PHP.
 unfold result in HP;eapply eliminate;[|exact HP].
 unfold raise;rewrite fact_rename;cbn [rename_term map].
 eapply ArithmeticSubstitutionLowerValues.below;[apply under;exact PHM|apply under;exact PHC|apply under;exact PHK|apply under;exact PHE|apply here|apply under;exact PHB].
Defined.
Definition selected_view G W T j k v h x
 (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W))
 (HK:derives G (Le k j))
 (HE:derives G (Eq x v))
 (HP:derives G (result W T k j h)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (push 2 W G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite model_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite fact_rename in PHC;cbn [rename_term map] in PHC.
 pose proof (push 2 W G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 2 W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 2 W G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula] in PHE;cbn [rename_term map] in PHE.
 pose proof (push 2 W G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite result_rename in PHP;cbn [rename_term map] in PHP.
 unfold result in HP;eapply eliminate;[|exact HP].
 unfold raise;rewrite fact_rename;cbn [rename_term map].
 eapply ArithmeticSubstitutionLowerValues.selected;[apply under;exact PHM|apply under;exact PHC|apply under;exact PHK|apply under;exact PHE|apply here|apply under;exact PHB].
Defined.
Definition below G W T j k u v a i s x h (HM:derives G (model W T (Succ W)))
 (HK:derives G (Le k j)) (HN:derives G (fact T (Succ W) Natural [a;i])) (HI:derives G (Le (Succ i) j))
 (HC:derives G (fact T (Succ W) Code [v]))
 (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
 (HX:derives G (fact T (Succ W) Shift [k;s;x])) (HH:derives G (fact T (Succ W) Shift [k;unary TVar a;h]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.below_value G W T j u a i s HM HN HI HS) as ES.
 eapply below_view;[exact HM|exact HC|exact HB|exact HI| |].
 - eapply ArithmeticShiftFunctionality.shift_unique;[exact HM| |exact HH].
   eapply transport;[|exact HX ]. split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
 - exact (ArithmeticShiftIndexView.variable_view G W T k a i h HM HN HH).
Defined.
Definition selected G W T j k u v a s x h (HM:derives G (model W T (Succ W)))
 (HK:derives G (Le k j)) (HN:derives G (fact T (Succ W) Natural [a;j])) (HC:derives G (fact T (Succ W) Code [v]))
 (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
 (HX:derives G (fact T (Succ W) Shift [k;s;x])) (HV:derives G (fact T (Succ W) Shift [k;u;v]))
 (HH:derives G (fact T (Succ W) Shift [k;unary TVar a;h]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.selected_value G W T j u a s HM HN HS) as ES.
 eapply selected_view;[exact HM|exact HC|exact HB|exact HK| |].
 - eapply ArithmeticShiftFunctionality.shift_unique;[exact HM| |exact HV].
   eapply transport;[|exact HX ]. split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
 - exact (ArithmeticShiftIndexView.variable_view G W T k a j h HM HN HH).
Defined.
Definition above_input G W T j k v i h x c z
 (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W))
 (HK:derives G (Le k j))
 (HI:derives G (Le j i))
 (HP:derives G (point T (Succ W) k (Succ i) h c z))
 (HQ:derives G (result W T k i x)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (push 2 W G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite model_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite fact_rename in PHC;cbn [rename_term map] in PHC.
 pose proof (push 2 W G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 2 W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 2 W G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;cbn [rename_term map] in PHI.
 pose proof (push 2 W G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite point_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 2 W G _ HQ) as PHQ;unfold raise in PHQ;cbn [rename_formula] in PHQ;rewrite result_rename in PHQ;cbn [rename_term map] in PHQ.
 unfold result in HQ;eapply eliminate;[|exact HQ].
 unfold raise;rewrite fact_rename;cbn [rename_term map].
 eapply ArithmeticSubstitutionLowerValues.above;[apply under;exact PHM|apply under;exact PHC|apply under;exact PHK|apply under;exact PHI|apply under;exact PHP|apply here|apply under;exact PHB].
Defined.
Definition above_views G W T j k v i h x
 (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v]))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W))
 (HK:derives G (Le k j))
 (HI:derives G (Le j i))
 (HP:derives G (result W T k (Succ i) h))
 (HQ:derives G (result W T k i x)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (push 2 W G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite model_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite fact_rename in PHC;cbn [rename_term map] in PHC.
 pose proof (push 2 W G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 2 W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 2 W G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;cbn [rename_term map] in PHI.
 pose proof (push 2 W G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite result_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 2 W G _ HQ) as PHQ;unfold raise in PHQ;cbn [rename_formula] in PHQ;rewrite result_rename in PHQ;cbn [rename_term map] in PHQ.
 unfold result in HP;eapply eliminate;[|exact HP].
 unfold raise;rewrite fact_rename;cbn [rename_term map].
 eapply above_input;[apply under;exact PHM|apply under;exact PHC|apply under;exact PHB|apply under;exact PHK|apply under;exact PHI|apply here|apply under;exact PHQ].
Defined.
Definition above G W T j k u v a i b s x h (HM:derives G (model W T (Succ W)))
 (HK:derives G (Le k j))
 (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HB:derives G (fact T (Succ W) Natural [b;i]))
 (HJ:derives G (Le j i)) (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
 (HX:derives G (fact T (Succ W) Shift [k;s;x])) (HH:derives G (fact T (Succ W) Shift [k;unary TVar a;h]))
 (HC:derives G (fact T (Succ W) Code [v])) (HW:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) :
 derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.above_value G W T j u a i b s HM HN HB HJ HS) as ES.
 eapply above_views;[exact HM|exact HC|exact HW|exact HK|exact HJ| |].
 - exact (ArithmeticShiftIndexView.variable_view G W T k a (Succ i) h HM HN HH).
 - eapply ArithmeticShiftIndexView.variable_view;[exact HM|exact HB|].
   eapply transport;[|exact HX ]. split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticSubstitutionLowerLeaves.
Print Assumptions ArithmeticSubstitutionLowerLeaves.sort.
Print Assumptions ArithmeticSubstitutionLowerLeaves.below.
Print Assumptions ArithmeticSubstitutionLowerLeaves.selected.
Print Assumptions ArithmeticSubstitutionLowerLeaves.above.

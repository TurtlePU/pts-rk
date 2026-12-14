(** All literal original substitution leaf branches construct interchange. The final head bound, real Code guard, numeral facts and previously constructed cancellation remain explicit inputs to these local rule steps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeLeaves ArithmeticSubstitutionInterchangeAbove ArithmeticSubstitutionVariableCases ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments ArithmeticModelCarrier.
Module ArithmeticSubstitutionInterchangeLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeLeaves.ArithmeticSubstitutionInterchangeLeaves ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Definition sort_step G B R W T j k u v sv w t s x h (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W))) (HC:derives G (Le B W))
 (HJ:derives G (Le j k)) (HD:derives G (fact T (Succ W) Code [w]))
 (Hfirst:derives G (fact T (Succ W) Substitute [j;u;t;s]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;s;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;t;h]))
 (HW:derives G (fact T (Succ W) Substitute [k;v;u;w]))
 (Hcancel:derives G (fact T (Succ W) Substitute [j;w;sv;v]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) :
 branch subst_sort G B R (Succ B) (invoke Substitute [j;u;t;s]) (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 set (l:=4).
 pose proof (push l B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS;cbn [rename_term map] in PMS.
 pose proof (push l B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT;cbn [rename_term map] in PMT.
 pose proof (push l B G _ HC) as PHC;unfold raise in PHC;cbn [rename_term map] in PHC.
 pose proof (push l B G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push l B G _ HD) as PHD;unfold raise in PHD;rewrite fact_rename in PHD;cbn [rename_term map] in PHD.
 pose proof (push l B G _ Hfirst) as PHfirst;unfold raise in PHfirst;rewrite fact_rename in PHfirst;cbn [rename_term map] in PHfirst.
 pose proof (push l B G _ Hsecond) as PHsecond;unfold raise in PHsecond;rewrite fact_rename in PHsecond;cbn [rename_term map] in PHsecond.
 pose proof (push l B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [rename_term map] in PHH.
 pose proof (push l B G _ HW) as PHW;unfold raise in PHW;rewrite fact_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (push l B G _ Hcancel) as PHcancel;unfold raise in PHcancel;rewrite fact_rename in PHcancel;cbn [rename_term map] in PHcancel.
 pose proof (push l B G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 unfold branch,raise;rewrite fact_rename;cbn [map];fold l.
 match goal with |-derives ?C _=>
 pose proof (argument C subst_sort R (Succ B) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [j;u;t;s] 2 eq_refl (here _ _)) as HI;
 pose proof (premise C subst_sort R (Succ B) (invoke Substitute [j;u;t;s]) 1 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as Hnum end.
 eapply sort;[relax PMT|relax PHJ| |relax PHD| |relax PHsecond| |relax PHB].
 - eapply ArithmeticModelCarrier.original_fact;[relax PHC|relax PMS|relax PMT|exact Hnum].
 - eapply transport;[|relax PHfirst]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHH]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]]. Defined.
Definition variable_step G q B R W T j k u v sv w t s x h (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W))) (HC:derives G (Le B W))
 (HJ:derives G (Le j k)) (HD:derives G (fact T (Succ W) Code [w]))
 (Hfirst:derives G (fact T (Succ W) Substitute [j;u;t;s]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;s;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;t;h]))
 (HW:derives G (fact T (Succ W) Substitute [k;v;u;w]))
 (Hcancel:derives G (fact T (Succ W) Substitute [j;w;sv;v]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) :
 branch (clause q) G B R (Succ B) (invoke Substitute [j;u;t;s]) (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 set (l:=size q).
 pose proof (push l B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS;cbn [rename_term map] in PMS.
 pose proof (push l B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT;cbn [rename_term map] in PMT.
 pose proof (push l B G _ HC) as PHC;unfold raise in PHC;cbn [rename_term map] in PHC.
 pose proof (push l B G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push l B G _ HD) as PHD;unfold raise in PHD;rewrite fact_rename in PHD;cbn [rename_term map] in PHD.
 pose proof (push l B G _ Hfirst) as PHfirst;unfold raise in PHfirst;rewrite fact_rename in PHfirst;cbn [rename_term map] in PHfirst.
 pose proof (push l B G _ Hsecond) as PHsecond;unfold raise in PHsecond;rewrite fact_rename in PHsecond;cbn [rename_term map] in PHsecond.
 pose proof (push l B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [rename_term map] in PHH.
 pose proof (push l B G _ HW) as PHW;unfold raise in PHW;rewrite fact_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (push l B G _ Hcancel) as PHcancel;unfold raise in PHcancel;rewrite fact_rename in PHcancel;cbn [rename_term map] in PHcancel.
 pose proof (push l B G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite invoke_rename in PHB;cbn [rename_term map] in PHB.
 unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map];fold l.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) R (Succ B) Substitute [Var 0;Var 1;unary TVar (Var 2);output q] [j;u;t;s] 0 (head_exact q) (here _ _)) as Hcut;
 pose proof (argument C (clause q) R (Succ B) Substitute [Var 0;Var 1;unary TVar (Var 2);output q] [j;u;t;s] 2 (head_exact q) (here _ _)) as HI;
 pose proof (input_fact C q R (Succ B) (invoke Substitute [j;u;t;s]) (here _ _)) as HnumS
 end.
 rewrite local_size in Hcut,HI,HnumS;fold l in Hcut,HI,HnumS;cbn [nth] in Hcut,HI.
 match goal with |-derives ?C _=>
 assert (Hnum:derives C (fact (up l T) (Succ (up l W)) Natural [Var 2;number q]))
 by (exact (ArithmeticModelCarrier.original_fact C (up l B) (up l W) (up l R) (up l T) Natural [Var 2;number q] (under _ _ _ PHC) (under _ _ _ PMS) (under _ _ _ PMT) HnumS));
 assert (Hsub:derives C (fact (up l T) (Succ (up l W)) Substitute [up l j;up l u;unary TVar (Var 2);up l s]))
 by (eapply transport;[|relax PHfirst];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]]);
 assert (Hthird:derives C (fact (up l T) (Succ (up l W)) Substitute [Succ (up l k);up l sv;unary TVar (Var 2);up l h]))
 by (eapply transport;[|relax PHH];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]])
 end.
 destruct q;cbn [number] in Hnum.
 - eapply below;[relax PMT|relax PHJ|exact Hnum| |relax PHD|exact Hsub|relax PHsecond|exact Hthird|relax PHB].
   eapply right_equality;[exact Hcut|]. exact (and_left _ _ _ (tests _ subst_below R (Succ B) (invoke Substitute [j;u;t;s]) (here _ _))).
 - eapply selected;[relax PMT|relax PHJ| |relax PHD|exact Hsub|relax PHsecond|exact Hthird|relax PHW|relax PHB].
   eapply transport;[|exact Hnum]. split;[apply eq_reflexivity|split;[exact Hcut|exact tt]].
 - match goal with |-derives ?C _=>
   pose proof (premise C subst_above R (Succ B) (invoke Substitute [j;u;t;s]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HpredS;
   pose proof (ArithmeticModelCarrier.original_fact C (up l B) (up l W) (up l R) (up l T) Natural [Var 3;Var 4] (under _ _ _ PHC) (under _ _ _ PMS) (under _ _ _ PMT) HpredS) as Hpred end.
   eapply ArithmeticSubstitutionInterchangeAbove.above;[relax PMT|exact Hnum|exact Hpred| |relax PHJ|relax PHD|exact Hsub|relax PHsecond|exact Hthird|relax PHcancel|relax PHB].
   eapply left_equality;[exact Hcut|]. exact (and_left _ _ _ (tests _ subst_above R (Succ B) (invoke Substitute [j;u;t;s]) (here _ _))). Defined.

End ArithmeticSubstitutionInterchangeLeafSteps.

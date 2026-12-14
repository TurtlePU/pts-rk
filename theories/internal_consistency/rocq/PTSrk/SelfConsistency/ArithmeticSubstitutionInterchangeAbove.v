(** The variable-above case reuses the literal three second-substitution clauses. Their original numeral witnesses supply both predecessor codes; no new numeral table or semantic decoding is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeLeaves ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards ArithmeticSubstitutionVariableValues ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments ArithmeticConstructorInversion.
Module ArithmeticSubstitutionInterchangeAbove.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeLeaves.ArithmeticSubstitutionInterchangeLeaves ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards.ArithmeticSubstitutionVariableGuards ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Definition variable_branch G q W T j k v sv w a i b x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HP:derives G (fact T (Succ W) Natural [b;i]))
 (HJI:derives G (Le j i)) (HJK:derives G (Le j k)) (HC:derives G (fact T (Succ W) Code [w]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;unary TVar b;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (Hcancel:derives G (fact T (Succ W) Substitute [j;w;sv;v]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) :
 branch (clause q) G W T (Succ W) (invoke Substitute [k;v;unary TVar b;x]) (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 set (l:=local_count (clause q)).
 pose proof (push l W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM;cbn [rename_term map] in PM.
 pose proof (push l W G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [rename_term map] in PN.
 pose proof (push l W G _ HP) as PP;unfold raise in PP;rewrite fact_rename in PP;cbn [rename_term map] in PP.
 pose proof (push l W G _ HJI) as PJI;unfold raise in PJI;cbn [rename_term map] in PJI.
 pose proof (push l W G _ HJK) as PJK;unfold raise in PJK;cbn [rename_term map] in PJK.
 pose proof (push l W G _ HC) as PC;unfold raise in PC;rewrite fact_rename in PC;cbn [rename_term map] in PC.
 pose proof (push l W G _ Hsecond) as Psecond;unfold raise in Psecond;rewrite fact_rename in Psecond;cbn [rename_term map] in Psecond.
 pose proof (push l W G _ HH) as PH;unfold raise in PH;rewrite fact_rename in PH;cbn [rename_term map] in PH.
 pose proof (push l W G _ Hcancel) as Pcancel;unfold raise in Pcancel;rewrite fact_rename in Pcancel;cbn [rename_term map] in Pcancel.
 pose proof (push l W G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [rename_term map] in PB.
 unfold branch,raise;rewrite fact_rename;cbn [map];fold l.
 match goal with |-derives ?C _=>
 pose proof (input_agreement C q W T k v b i x (under _ _ _ PM) (under _ _ _ PP) (here _ _)) as HI;
 pose proof (clause_side C q T W k v b i x HI (here _ _)) as Hside
 end.
 fold l in HI,Hside;destruct q;cbn [side] in Hside.
 - eapply above_below;[relax PM|relax PN|relax PP|relax PJI|exact Hside|relax PC|relax Psecond|relax PH|relax PB].
 - eapply above_selected;[relax PM| | |relax Psecond|relax PH|relax Pcancel].
   + eapply transport;[|relax PN]. split;[apply eq_reflexivity|split;[apply successor;exact Hside|exact tt]].
   + eapply transport;[|relax PP]. split;[apply eq_reflexivity|split;[exact Hside|exact tt]].
 - pose proof (and_left _ _ _ HI) as Hcut.
   pose proof (and_right _ _ _ (and_right _ _ _ HI)) as Hindex.
   match goal with |-derives ?C _=>pose proof (premise C subst_above T (Succ W) (invoke Substitute [k;v;unary TVar b;x]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as Hpred end.
   eapply above_above;[relax PM| | |exact Hpred|relax PJK| |relax PC|relax Psecond|relax PH|relax PB].
   + eapply transport;[|relax PN]. split;[apply eq_reflexivity|split;[apply successor,symmetry;exact Hindex|exact tt]].
   + eapply transport;[|relax PP]. split;[apply eq_reflexivity|split;[apply symmetry;exact Hindex|exact tt]].
   + eapply left_equality;[exact Hcut|].
     exact (and_left _ _ _ (tests _ subst_above T (Succ W) (invoke Substitute [k;v;unary TVar b;x]) (here _ _))). Defined.
Definition variables G W T j k v sv w a i b x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HP:derives G (fact T (Succ W) Natural [b;i]))
 (HJI:derives G (Le j i)) (HJK:derives G (Le j k)) (HC:derives G (fact T (Succ W) Code [w]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;unary TVar b;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (Hcancel:derives G (fact T (Succ W) Substitute [j;w;sv;v]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 eapply run;[|exact (substitution_invert G TVar W T (Succ W) k v b x HM Hsecond)].
 change (branches [subst_below;subst_selected;subst_above] G W T (Succ W) (invoke Substitute [k;v;unary TVar b;x]) (fact T (Succ W) Substitute [j;w;h;x])).
 split;[exact (variable_branch G Below W T j k v sv w a i b x h HM HN HP HJI HJK HC Hsecond HH Hcancel HB)|].
 split;[exact (variable_branch G Selected W T j k v sv w a i b x h HM HN HP HJI HJK HC Hsecond HH Hcancel HB)|].
 split;[exact (variable_branch G Above W T j k v sv w a i b x h HM HN HP HJI HJK HC Hsecond HH Hcancel HB)|exact tt]. Defined.
Definition above G W T j k u v sv w a i b s x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HP:derives G (fact T (Succ W) Natural [b;i]))
 (HJI:derives G (Le j i)) (HJK:derives G (Le j k)) (HC:derives G (fact T (Succ W) Code [w]))
 (Hfirst:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;s;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (Hcancel:derives G (fact T (Succ W) Substitute [j;w;sv;v]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.above_value G W T j u a i b s HM HN HP HJI Hfirst) as ES.
 eapply variables;[exact HM|exact HN|exact HP|exact HJI|exact HJK|exact HC| |exact HH|exact Hcancel|exact HB].
 eapply transport;[|exact Hsecond]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]. Defined.

End ArithmeticSubstitutionInterchangeAbove.

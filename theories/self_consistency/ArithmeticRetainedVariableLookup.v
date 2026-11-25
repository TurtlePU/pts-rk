(** The classifier of an outer variable after insertion is the original
    shift of its declaration. Weakening preserves its literal sort. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticLookupCases ArithmeticLookupFunctionality ArithmeticCallArguments
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypedInsertion
 ArithmeticTypingShift ArithmeticTypingShiftWitnesses ArithmeticSelectedStampPrefixSupply ArithmeticTypedSourceTransfer ArithmeticTypedSourceWeakening
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypingFunctionality
 ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Module ArithmeticRetainedVariableLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Module SH:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Definition shift G W R D A i U C (M:derives G (model W R (Succ W))) (P:derives G (fact R (Succ W) Lookup [D;i;U]))
 (L:derives G (fact R (Succ W) Lookup [ext D A;Succ i;C])):derives G (fact R (Succ W) Shift [Zero;U;C]).
Proof.
 eapply ArithmeticHornCases.checker;[|exact M|eapply and_left;exact L|eapply and_right;exact L].
 change (ArithmeticHornCases.branches [lookup_zero;lookup_successor] G W R (Succ W) (invoke Lookup [ext D A;Succ i;C]) (fact R (Succ W) Shift [Zero;U;C])).
 split;[apply ArithmeticLookupCases.zero_rejects_successor|split;[|exact tt]];unfold ArithmeticHornCases.branch,raise;rewrite fact_rename.
 pose proof (push 5 W G _ M) as mm;unfold raise in mm;rewrite model_rename in mm.
 pose proof (push 5 W G _ P) as pp;unfold raise in pp;rewrite fact_rename in pp.
 match goal with |-derives ?K _=>let hd:=constr:(invoke Lookup [ext D A;Succ i;C]) in
 pose proof (ArithmeticLookupCases.details K true R (Succ W) D A (Succ i) C (here _ _)) as f;
 pose proof (ArithmeticLookupCases.lookup_premise K R (Succ W) hd (here _ _)) as lc;
 pose proof (ArithmeticLookupCases.shift_premise K true R (Succ W) hd (here _ _)) as sc;
 assert (ix:derives K (Eq (Var 2) (up 5 i))) by (eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left;do 2 eapply and_right;exact f]);
 assert (child:derives K (fact (up 5 R)(Succ (up 5 W)) Lookup [up 5 D;up 5 i;Var 3])) by
 (eapply ArithmeticCallArguments.three_equal;[eapply and_left;exact f|exact ix|apply eq_reflexivity|exact lc]);
 assert (agree:derives K (Eq (Var 3)(up 5 U))) by (eapply ArithmeticLookupFunctionality.lookup_unique;[apply under;exact mm|exact child|apply under;exact pp])
 end.
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact agree|do 3 eapply and_right;exact f|exact sc].
Qed.
Definition grade_at G F P n D A U C a av h hv b (M:derives G (SH.conditions F)) (I:derives G (inc P (src F)))
 (TA:derives G (typing P n D A (srt a))) (NA:derives G (norm P n A)) (AV:derives G (raw P Natural [a;av]))
 (TU:derives G (typing P n D U (srt h))) (HV:derives G (raw P Natural [h;hv]))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (S0:derives G (raw P Shift [Zero;U;C])):derives G (Eq (srt h)(srt b)).
Proof.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ I S0) as old.
 assert (sh:derives G (fact (SH.shift_table F)(Succ(SH.shift_bound F)) Shift [Zero;U;C])).
 { eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply ArithmeticTypingShiftCarrier.source_replacement_bound|apply ArithmeticTypingShiftCarrier.replacement_shift_bound];exact M|exact (SH.source_original _ _ M)|exact (SH.shift_original _ _ M)|exact old]. }
 pose proof (ArithmeticTypedInsertion.construct _ F n D A a av M (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I TA)
 (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I NA)(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I AV)) as insert.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I TU) as u0.
 pose proof (ArithmeticTypingShiftWitnesses.classifier _ F n D U h hv Zero M (zero _ _) u0 (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I HV)) as cz.
 pose proof (ArithmeticTypingShift.typing_transport _ F n D U (srt h) Zero (ext D A) C (srt h) M u0 (and_left _ _ _ insert) sh cz) as uc.
 eapply ArithmeticTypingFunctionality.type_unique;[exact (SH.target_original _ _ M)|exact (SH.target_auxiliary _ _ M)|eapply and_right;exact uc|eapply ArithmeticTypingShiftCarrier.auxiliary_fact;[exact M|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I TC)]].
Qed.
Theorem grade G P n D A U C a av h hv b (M:derives G (conditions P))
 (TA:derives G (typing P n D A (srt a))) (NA:derives G (norm P n A)) (AV:derives G (raw P Natural [a;av]))
 (TU:derives G (typing P n D U (srt h))) (HV:derives G (raw P Natural [h;hv]))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (S0:derives G (raw P Shift [Zero;U;C])):derives G (Eq (srt h)(srt b)).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.shift G (Add (syntax_bound P) (normal_bound P)));intros J f F m eq M0.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;cbn [rename_formula];rewrite !ArithmeticArgumentPruning.unary_rename.
 eapply (grade_at J F (rename_parameters f P) (rename_term f n)(rename_term f D)(rename_term f A)(rename_term f U)(rename_term f C)
 (rename_term f a)(rename_term f av)(rename_term f h)(rename_term f hv)(rename_term f b));[exact M0|exact (ArithmeticSelectedStampPrefixSupply.base J F _ mm M0 eq)|..].
 all:first [let z:=fresh in first [pose proof (m _ TA) as z|fail];rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in z;exact z
 |let z:=fresh in pose proof (m _ TU) as z;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in z;exact z
 |let z:=fresh in pose proof (m _ TC) as z;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z
 |let z:=fresh in pose proof (m _ NA) as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z
 |let z:=fresh in first [pose proof (m _ AV) as z;rewrite fact_rename in z;exact z|pose proof (m _ HV) as z;rewrite fact_rename in z;exact z|pose proof (m _ S0) as z;rewrite fact_rename in z;exact z]].
Qed.
End ArithmeticRetainedVariableLookup.
Print Assumptions ArithmeticRetainedVariableLookup.shift.
Print Assumptions ArithmeticRetainedVariableLookup.grade.

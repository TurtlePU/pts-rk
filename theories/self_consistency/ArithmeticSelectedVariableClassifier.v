(** The classifier actually accepted for de Bruijn zero is the weakening
    of the head declaration, with the same classifier sort. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticNaturalFunctionality ArithmeticLookupViews ArithmeticLookupCases ArithmeticHornCases ArithmeticCheckerRules ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypedSourceWeakening ArithmeticTypedSourceTransfer
 ArithmeticModelCarrier ArithmeticTypingFunctionality ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticSelectedVariableClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module SH:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation var:=(unary TVar).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Ltac carry m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Definition zero_shift G W R D A C (M:derives G (model W R (Succ W))) (L:derives G (fact R (Succ W) Lookup [ext D A;Zero;C])):
 derives G (fact R (Succ W) Shift [Zero;A;C]).
Proof.
 eapply ArithmeticHornCases.checker;[|exact M|eapply and_left;exact L|eapply and_right;exact L].
 change (ArithmeticHornCases.branches [lookup_zero;lookup_successor] G W R (Succ W) (invoke Lookup [ext D A;Zero;C]) (fact R (Succ W) Shift [Zero;A;C])).
 split;[|split;[apply ArithmeticLookupCases.successor_rejects_zero|exact tt]];unfold ArithmeticHornCases.branch,raise;rewrite fact_rename.
 match goal with |-derives ?K _=>pose proof (ArithmeticLookupCases.details K false R (Succ W) D A Zero C (here _ _)) as d;
 pose proof (ArithmeticLookupCases.shift_premise K false R (Succ W) (invoke Lookup [ext D A;Zero;C]) (here _ _)) as h end.
 eapply ArithmeticFactTransport.transport;[|exact h];split;[apply eq_reflexivity|split;[exact (and_left _ _ _ (and_right _ _ _ d))|split;[do 3 eapply and_right;exact d|exact tt]]].
Defined.
Definition at_index G P n D a i C (M:derives G (conditions P)) (N:derives G (raw P Natural [a;i]))
 (T:derives G (typing P n D (var a) C)):derives G (And (Le (Succ i) n) (raw P Lookup [D;i;C])).
Proof.
 pose (V:=normal_bound P);pose (R:=syntax_table P);pose (d:=Succ(syntax_bound P));pose (tab:=normal_table P).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TVar V R d tab (Succ V) n D a C (normal_model _ _ M) T)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;cbn [rename_formula];rewrite fact_rename.
 match goal with |-derives ?K _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in let xs:=constr:([n;D;var a;C]) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument K rule R d tab (Succ V) (ArithmeticNormalizedProgram.slot ty) [Var 0;Var 1;var(Var 2);Var 4] xs) in
 pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 1 eq_refl (here _ _)) as ec;pose proof (arg 2 eq_refl (here _ _)) as ea;pose proof (arg 3 eq_refl (here _ _)) as et;
 let q:=constr:(ArithmeticNormalizedProgram.query ty xs) in
 pose proof (and_left _ _ _ (ArithmeticRelativeHornArguments.tests K rule R d tab (Succ V) q (here _ _))) as scope;pose proof (ArithmeticRelativeHornArguments.external_premise K rule R d tab (Succ V) q 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as nv;
 pose proof (ArithmeticRelativeHornArguments.external_premise K rule R d tab (Succ V) q 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as lk end.
 cbn [nth] in ea;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
 pose proof (push 5 V G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 5 V G _ N) as nn;unfold raise in nn;rewrite fact_rename in nn.
 match goal with |-derives ?K _=>assert (index_eq:derives K (Eq (Var 3) (up 5 i))) end.
 { eapply ArithmeticNaturalFunctionality.natural_unique;[apply original_model,under;exact mm| |apply under;exact nn].
   eapply ArithmeticFactTransport.transport;[|exact nv];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ea|split;[apply eq_reflexivity|exact tt]]. }
 apply and_intro;[eapply right_equality;[exact en|eapply left_equality;[apply successor;exact index_eq|exact scope]]|].
 eapply ArithmeticFactTransport.transport;[|exact lk];split;[exact ec|split;[exact index_eq|split;[exact et|exact tt]]].
Defined.
Definition variable_lookup G P n D a C (M:derives G (conditions P)) (N:derives G (raw P Natural [a;Zero]))
 (T:derives G (typing P n D (var a) C)):derives G (raw P Lookup [D;Zero;C]):=and_right _ _ _ (at_index G P n D a Zero C M N T).
Theorem variable_shift G P n D A a C (M:derives G (conditions P)) (N:derives G (raw P Natural [a;Zero]))
 (T:derives G (typing P (Succ n)(ext D A)(var a) C)):derives G (raw P Shift [Zero;A;C]).
Proof. eapply zero_shift;[exact (original_model _ _ M)|eapply variable_lookup;[exact M|exact N|exact T]]. Qed.
Definition grade_at G F P n D A C a av b (M:derives G (SH.conditions F)) (I:derives G (inc P (src F)))
 (A0:derives G (typing P n D A (srt a))) (N:derives G (norm P n A)) (V:derives G (raw P Natural [a;av]))
 (C0:derives G (typing P (Succ n)(ext D A) C (srt b))) (S0:derives G (raw P Shift [Zero;A;C])):
 derives G (Eq (srt a) (srt b)).
Proof.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Shift _ I S0) as old.
 assert (ss:derives G (fact (SH.shift_table F)(Succ(SH.shift_bound F)) Shift [Zero;A;C])).
 { eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply ArithmeticTypingShiftCarrier.source_replacement_bound|apply ArithmeticTypingShiftCarrier.replacement_shift_bound];exact M|exact (SH.source_original _ _ M)|exact (SH.shift_original _ _ M)|exact old]. }
 pose proof (ArithmeticSelectedDeclarationHead.lookup G F n D A a av C M
 (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I A0) (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I N)
 (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I V) ss) as pairs.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ I C0) as ct.
 eapply ArithmeticTypingFunctionality.type_unique;[exact (SH.target_original _ _ M)|exact (SH.target_auxiliary _ _ M)|eapply and_left;eapply and_right;exact pairs|eapply ArithmeticTypingShiftCarrier.auxiliary_fact;[exact M|exact ct]].
Qed.
Theorem grade G P n D A C a av b (M:derives G (conditions P))
 (A0:derives G (typing P n D A (srt a))) (N:derives G (norm P n A)) (V:derives G (raw P Natural [a;av]))
 (C0:derives G (typing P (Succ n)(ext D A) C (srt b))) (S0:derives G (raw P Shift [Zero;A;C])):
 derives G (Eq (srt a) (srt b)).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.shift G (Add (syntax_bound P) (normal_bound P)));intros J f F m eq M0.
 pose (Y:=rename_parameters f P);pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 cbn [rename_formula];rewrite !ArithmeticArgumentPruning.unary_rename.
 eapply (grade_at J F Y (rn f n)(rn f D)(rn f A)(rn f C)(rn f a)(rn f av)(rn f b));[exact M0|exact (ArithmeticSelectedStampPrefixSupply.base J F Y mm M0 eq)| |carry m N ArithmeticHereditaryNormalSyntax.normal_rename|carry m V fact_rename| |carry m S0 fact_rename].
 - pose proof (m _ A0) as h;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof (m _ C0) as h;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
Qed.
End ArithmeticSelectedVariableClassifier.
Print Assumptions ArithmeticSelectedVariableClassifier.variable_shift.
Print Assumptions ArithmeticSelectedVariableClassifier.grade.

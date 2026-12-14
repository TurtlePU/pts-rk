(** A compact lambda typing contains its domain's genuine sorting premise.
    When a larger observer has already classified that domain, functionality
    identifies both the sort label and its numeral in the compact observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypingInversion ArithmeticTypingFunctionality ArithmeticNaturalFunctionality ArithmeticJointStructuralCases ArithmeticJointApplicationAssembly
 ArithmeticCallCongruence ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticFusedCompactDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Sort:=(unary TSort).
Definition grade K n D X a j:=And (typing K n D X (Sort a)) (ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Natural [a;j]).
Definition inclusion K Q:=And (conditions K) (And (conditions Q) (And (Le (syntax_bound K) (syntax_bound Q)) (Le (normal_bound K) (normal_bound Q)))).
Lemma grade_ren K n D X a j g:rename_formula g (grade K n D X a j)=grade (rename_parameters g K) (rename_term g n) (rename_term g D)
 (rename_term g X) (rename_term g a) (rename_term g j).
Proof. unfold grade;cbn [rename_formula];rewrite typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma inclusion_ren K Q g:rename_formula g (inclusion K Q)=inclusion (rename_parameters g K) (rename_parameters g Q).
Proof. unfold inclusion;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition align G K Q n D X a j z v (M:derives G (inclusion K Q)) (T:derives G (grade K n D X z v))
 (U:derives G (grade Q n D X a j)):derives G (grade K n D X a j).
Proof.
 assert (MK:derives G (conditions K)) by (get M). assert (MQ:derives G (conditions Q)) by (get M).
 pose proof (ArithmeticJointApplicationAssembly.normal_fact G K Q ArithmeticNormalizedProgram.Typing [n;D;X;Sort z] MK MQ ltac:(get M) ltac:(get M) ltac:(get T)) as TT.
 pose proof (ArithmeticJointStructuralCases.original_fact G K Q Natural [z;v] MK MQ ltac:(get M) ltac:(get T)) as VV.
 pose proof (ArithmeticTypingFunctionality.grade_unique G (normal_bound Q) (syntax_bound Q) (syntax_table Q) (normal_table Q) n D X z a
 (original_model _ _ MQ) (normal_model _ _ MQ) TT ltac:(get U)) as EA.
 assert (VV':derives G (ArithmeticCheckerFacts.fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;v])).
 { eapply ArithmeticFactTransport.transport;[|exact VV];split;[exact EA|split;[apply eq_reflexivity|exact tt]]. }
 pose proof (ArithmeticNaturalFunctionality.natural_unique G (syntax_bound Q) (syntax_table Q) a v j (original_model _ _ MQ) VV' ltac:(get U)) as EJ.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ T)];do 3 (split;[apply eq_reflexivity|]);split;[unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact EA]|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ T)];split;[exact EA|split;[exact EJ|exact tt]].
Defined.
Definition domain G K Q n D ann t X C a j (M:derives G (inclusion K Q)) (B:derives G (grade Q n D X a j))
 (T:derives G (typing K n D (Lam ann t) (Pi X C))):derives G (grade K n D X a j).
Proof.
 pose (V:=normal_bound K);pose (R:=syntax_table K);pose (m:=Succ (syntax_bound K));pose (T0:=normal_table K).
 pose proof (push 11 V G _ M) as pm;unfold raise in pm;rewrite inclusion_ren in pm.
 pose proof (push 11 V G _ B) as pb;unfold raise in pb;rewrite grade_ren in pb.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TLam V R m T0 (Succ V) n D _ (Pi X C)
 (normal_model _ _ ltac:(get M)) T)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite grade_ren.
 match goal with |-derives ?J _=>
 let rule:=constr:(ArithmeticNormalizedProgram.typing_lambda) in
 let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let ys:=constr:([n;D;Lam ann t;Pi X C]) in
 let args:=constr:(ArithmeticRelativeHornArguments.argument J rule R m T0 (Succ V) op [Var 0;Var 1;Lam (Var 2) (Var 3);Pi (Var 4) (Var 5)] ys) in
 let call:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing ys) in
 pose proof (args 0 eq_refl (here _ _)) as en;pose proof (args 1 eq_refl (here _ _)) as ed;
 pose proof (args 3 eq_refl (here _ _)) as ec;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise J rule R m T0 (Succ V) call 2 op [Var 0;Var 1;Var 4;Sort (Var 7)] ltac:(cbn;lia) eq_refl (here _ _)) as sd;
 pose proof (ArithmeticRelativeHornArguments.external_premise J rule R m T0 (Succ V) call 0 Natural [Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as na end.
 cbn [nth] in ec;unfold up in ec;rewrite ArithmeticBinaryConstructors.binary_rename in ec.
 eapply (align _ (up_parameters 11 K) (up_parameters 11 Q) (up 11 n) (up 11 D) (up 11 X) (up 11 a) (up 11 j) (Var 7) (Var 8));
 [apply under;exact pm|apply and_intro|apply under;exact pb];[|exact na].
 eapply ArithmeticFactTransport.transport;[|exact sd];split;[exact en|split;[exact ed|split;[eapply ArithmeticBinaryConstructors.binary_first;exact ec|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticFusedCompactDomain.
Print Assumptions ArithmeticFusedCompactDomain.domain.

(** Object-EA verification of both numerical labels at a beta redex. The
    function annotation is compared at its actual readback. Neither the
    redex nor the two operands need already be normal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticWorkerBodyLabelledBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Definition interfaces P n D ann body U K Z w T c j a d V e b s h:=
 And (read P n ann w Z) (And (sorted P n D ann a d) (And (typed P n D U T c j)
 (And (typed P (Succ n) (Ext D Z) body V e b) (sorted P n D K s h)))).
Lemma interfaces_rename P n D ann body U K Z w T c j a d V e b s h f:
 rename_formula f (interfaces P n D ann body U K Z w T c j a d V e b s h)=
 interfaces (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f ann) (rename_term f body)
 (rename_term f U) (rename_term f K) (rename_term f Z) (rename_term f w) (rename_term f T) (rename_term f c) (rename_term f j)
 (rename_term f a) (rename_term f d) (rename_term f V) (rename_term f e) (rename_term f b) (rename_term f s) (rename_term f h).
Proof. unfold interfaces;cbn [rename_formula];rewrite read_rename,!sorted_rename,!typed_rename,binary_rename;reflexivity. Qed.
Definition meet G P n D ann body U K Z w T c j a d V e b s h A C z k
 (M:derives G (conditions P)) (I:derives G (interfaces P n D ann body U K Z w T c j a d V e b s h))
 (TF:derives G (typing P n D (Lam ann body) (Pi A C))) (TU:derives G (typing P n D U A))
 (TC:derives G (typing P (Succ n) (Ext D A) C (Sort z))) (TK:derives G (typing P n D K (Sort z)))
 (NZ:derives G (number P z k)):derives G (And (Eq j d) (Eq b h)).
Proof.
 pose proof (ArithmeticWorkerBodyLabelledLambda.lambda G P n D ann body A C Z w a d M TF (and_left _ _ _ I)
 (and_left _ _ _ (and_right _ _ _ I))) as HF.
 pose proof (and_right _ _ _ (and_right _ _ _ I)) as J.
 apply and_intro.
 - eapply (typed_unique G P n D U T c j A a d M);[exact (and_left _ _ _ J)|].
   apply and_intro;[exact TU|exact (and_left _ _ _ (and_right _ _ _ HF))].
 - eapply transitivity with (t:=k).
   + eapply (typed_unique G P (Succ n) (Ext D Z) body V e b C z k M);[exact (and_left _ _ _ (and_right _ _ _ J))|].
     apply and_intro;[exact (and_right _ _ _ (and_right _ _ _ HF))|apply and_intro;[|exact NZ]].
     eapply ArithmeticFactTransport.transport;[|exact TC].
     split;[apply eq_reflexivity|split;[apply binary_equal;[apply eq_reflexivity|apply symmetry;exact (and_left _ _ _ HF)]|
      split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
   + eapply (sorted_unique G P n D K z k s h M);[apply and_intro;assumption|exact (and_right _ _ _ (and_right _ _ _ J))].
Defined.
Theorem matches G P n D ann body U K Z w T c j a d V e b s h
 (M:derives G (conditions P)) (I:derives G (interfaces P n D ann body U K Z w T c j a d V e b s h))
 (AP:derives G (typing P n D (App (Lam ann body) U) K)):derives G (And (Eq j d) (Eq b h)).
Proof.
 pose (R:=syntax_table P);pose (m:=Succ (syntax_bound P));pose (N:=normal_bound P);pose (H:=normal_table P).
 pose proof (push 15 N G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 15 N G _ I) as ii;unfold raise in ii;rewrite interfaces_rename in ii.
 eapply run;[|exact (ArithmeticTypingInversion.typing_invert G TApp N R m H (Succ N) n D _ K (normal_model G P M) AP)].
 split;[|exact tt];unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?J _=>
 let rule:=constr:(ArithmeticNormalizedProgram.typing_application) in
 let slot:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let xs:=constr:([Var 0;Var 1;App (Var 2) (Var 3);Var 6]) in
 let ys:=constr:([n;D;App (Lam ann body) U;K]) in
 let call:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing ys) in
 let args:=constr:(argument J rule R m H (Succ N) slot xs ys) in
 let rcl:=constr:(recursive_premise J rule R m H (Succ N) call) in
 pose proof (args 0 eq_refl (here _ _)) as en;pose proof (args 1 eq_refl (here _ _)) as ed;
 pose proof (args 2 eq_refl (here _ _)) as subj;pose proof (args 3 eq_refl (here _ _)) as obj;
 pose proof (rcl 0 slot [Var 0;Var 1;Var 2;Pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl (here _ _)) as tf;
 pose proof (rcl 1 slot [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as tu;
 pose proof (rcl 4 slot [Succ (Var 0);Ext (Var 1) (Var 4);Var 5;Sort (Var 11)] ltac:(cbn;lia) eq_refl (here _ _)) as tc;
 pose proof (rcl 5 slot [Var 0;Var 1;Var 6;Sort (Var 11)] ltac:(cbn;lia) eq_refl (here _ _)) as tk;
 pose proof (external_premise J rule R m H (Succ N) call 1 Natural [Var 11;Var 12] ltac:(cbn;lia) eq_refl (here _ _)) as nz end.
 cbn [nth] in subj;unfold up in subj;rewrite !binary_rename in subj.
 eapply meet with (A:=Var 4) (C:=Var 5) (z:=Var 11) (k:=Var 12);[apply under;exact mm|apply under;exact ii| | | | |exact nz].
 - eapply ArithmeticFactTransport.transport;[|exact tf];split;[exact en|split;[exact ed|split;[eapply binary_first;exact subj|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact tu];split;[exact en|split;[exact ed|split;[eapply binary_second;exact subj|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact tc];split;[apply successor;exact en|split;[apply binary_equal;[exact ed|apply eq_reflexivity]|
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact tk];split;[exact en|split;[exact ed|split;[exact obj|split;[apply eq_reflexivity|exact tt]]]].
Qed.
End ArithmeticWorkerBodyLabelledBeta.
Print Assumptions ArithmeticWorkerBodyLabelledBeta.matches.

(** An actual typing of an application in a restricted observer forces its
    complete intermediate product classifier to occur in that observer.
    The caller can identify the classifier in a different, larger table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticFusedCompactDomain
 ArithmeticTypingInversion ArithmeticTypingFunctionality ArithmeticJointApplicationAssembly ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallBounds ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticFusedForcedClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation Ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation inc:=ArithmeticFusedCompactDomain.inclusion.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition children K n D f u A B:=And (typing K n D f (pi A B)) (And (typing K n D u A) (Le (pi A B) (normal_bound K))).
Lemma children_ren K n D f u A B g:rename_formula g (children K n D f u A B)=children (rename_parameters g K) (rename_term g n) (rename_term g D)
 (rename_term g f) (rename_term g u) (rename_term g A) (rename_term g B).
Proof. unfold children;cbn [rename_formula];rewrite !typing_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition align G K S n D f u a b A B (I:derives G (inc K S))
 (F:derives G (typing K n D f (pi a b))) (U:derives G (typing K n D u a)) (T:derives G (typing S n D f (pi A B))):
 derives G (children K n D f u A B).
Proof.
 assert (MK:derives G (conditions K)) by (get I). assert (MS:derives G (conditions S)) by (get I).
 pose proof (ArithmeticJointApplicationAssembly.normal_fact G K S Ty [n;D;f;pi a b] MK MS ltac:(get I) ltac:(get I) F) as FF.
 pose proof (ArithmeticTypingFunctionality.type_unique _ _ _ _ _ n D f (pi a b) (pi A B) (original_model _ _ MS) (normal_model _ _ MS) FF T) as E.
 assert (FH:derives G (typing K n D f (pi A B))) by
 (eapply ArithmeticFactTransport.transport;[|exact F];do 3 (split;[apply eq_reflexivity|]);split;[exact E|exact tt]).
 apply and_intro;[exact FH|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact U];do 3 (split;[apply eq_reflexivity|]);split;[exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ E)|exact tt].
 - exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ Ty [n;D;f;pi A B] 3 FH).
Defined.
Definition invert G K S n D f u C A B (I:derives G (inc K S))
 (T:derives G (typing S n D f (pi A B))) (H:derives G (typing K n D (ap f u) C)):derives G (children K n D f u A B).
Proof.
 pose (V:=normal_bound K);pose (R:=syntax_table K);pose (m:=Succ (syntax_bound K));pose (W:=normal_table K).
 pose proof (push 15 V G _ I) as PI;unfold raise in PI;rewrite ArithmeticFusedCompactDomain.inclusion_ren in PI.
 pose proof (push 15 V G _ T) as PT;unfold raise in PT;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in PT.
 eapply ArithmeticRelativeHornCases.run;[|eapply (ArithmeticTypingInversion.typing_invert G TApp V R m W (Succ V) n D _ C);
 [apply (normal_model _ K);get I|exact H]].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite children_ren.
 match goal with |-derives ?J _=>
 let rule:=constr:(ArithmeticNormalizedProgram.typing_application) in let op:=constr:(ArithmeticNormalizedProgram.slot Ty) in
 let ys:=constr:([n;D;ap f u;C]) in let call:=constr:(ArithmeticNormalizedProgram.query Ty ys) in
 let args:=constr:(ArithmeticRelativeHornArguments.argument J rule R m W (Succ V) op [Var 0;Var 1;ap (Var 2) (Var 3);Var 6] ys) in
 pose proof (args 0 eq_refl (here _ _)) as en;pose proof (args 1 eq_refl (here _ _)) as ed;pose proof (args 2 eq_refl (here _ _)) as et;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise J rule R m W (Succ V) call 0 op [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl (here _ _)) as fh;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise J rule R m W (Succ V) call 1 op [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as uh end.
 cbn [nth] in et;unfold up in et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 eapply (align _ (up_parameters 15 K) (up_parameters 15 S) (up 15 n) (up 15 D) (up 15 f) (up 15 u) (Var 4) (Var 5) (up 15 A) (up 15 B));
 [apply under;exact PI| | |apply under;exact PT].
 - eapply ArithmeticFactTransport.transport;[|exact fh];split;[exact en|split;[exact ed|split;[eapply ArithmeticBinaryConstructors.binary_first;exact et|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact uh];split;[exact en|split;[exact ed|split;[eapply ArithmeticBinaryConstructors.binary_second;exact et|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition overlap G K S n D f g x C A B a b a' b'
 (I:derives G (inc K S)) (H:derives G (typing K n D (ap (ap f x) (ap g x)) C))
 (F:derives G (typing S n D (ap f x) (pi A B)))
 (F0:derives G (typing S n D f (pi a b))) (G0:derives G (typing S n D g (pi a' b'))):
 derives G (And (children K n D (ap f x) (ap g x) A B) (And (children K n D f x a b) (And (children K n D g x a' b') (Le A (normal_bound K))))).
Proof.
 pose proof (invert _ _ _ _ _ _ _ _ _ _ I F H) as OUT.
 apply and_intro;[exact OUT|apply and_intro;[eapply invert;[exact I|exact F0|get OUT]|]].
 apply and_intro;[eapply invert;[exact I|exact G0|get OUT]|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|get OUT].
Defined.
End ArithmeticFusedForcedClassifier.
Print Assumptions ArithmeticFusedForcedClassifier.invert.
Print Assumptions ArithmeticFusedForcedClassifier.overlap.

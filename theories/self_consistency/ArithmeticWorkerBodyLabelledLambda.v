(** The numerical interface of a genuine lambda typing at its canonical
    binder context. The annotation may still reduce; its given readback
    is compared to the rule's actual readback by functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion
 ArithmeticTypingFunctionality ArithmeticReadbackFunctionality ArithmeticNaturalFunctionality ArithmeticTreeDeductions ArithmeticCallCongruence.
Module ArithmeticWorkerBodyLabelledLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Definition number P a i:=fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i].
Definition sorted P n D t a i:=And (typing P n D t (Sort a)) (number P a i).
Definition typed P n D t T a i:=And (typing P n D t T) (sorted P n D T a i).
Definition read P n t w u:=ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P))
 ArithmeticNormalizedProgram.ReadN [n;t;w;u].
Lemma number_rename P a i f:rename_formula f (number P a i)=number (rename_parameters f P) (rename_term f a) (rename_term f i).
Proof. unfold number;rewrite fact_rename;reflexivity. Qed.
Lemma sorted_rename P n D t a i f:rename_formula f (sorted P n D t a i)=sorted (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f a) (rename_term f i).
Proof. unfold sorted;cbn [rename_formula];rewrite typing_rename,unary_rename,number_rename;reflexivity. Qed.
Lemma typed_rename P n D t T a i f:rename_formula f (typed P n D t T a i)=typed (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f a) (rename_term f i).
Proof. unfold typed;cbn [rename_formula];rewrite typing_rename,sorted_rename;reflexivity. Qed.
Lemma read_rename P n t w u f:rename_formula f (read P n t w u)=read (rename_parameters f P)
 (rename_term f n) (rename_term f t) (rename_term f w) (rename_term f u).
Proof. unfold read;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition sorted_unique G P n D t a i b j (M:derives G (conditions P))
 (A:derives G (sorted P n D t a i)) (B:derives G (sorted P n D t b j)):derives G (Eq i j).
Proof.
 pose proof (ArithmeticTypingFunctionality.grade_unique G _ _ _ _ n D t a b (original_model G P M) (normal_model G P M)
 (and_left _ _ _ A) (and_left _ _ _ B)) as E.
 eapply (ArithmeticNaturalFunctionality.natural_unique G _ _ a i j);[exact (original_model G P M)|exact (and_right _ _ _ A)|].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ B)];split;[apply symmetry;exact E|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition typed_unique G P n D t T a i V b j (M:derives G (conditions P))
 (A:derives G (typed P n D t T a i)) (B:derives G (typed P n D t V b j)):derives G (Eq i j).
Proof.
 pose proof (ArithmeticTypingFunctionality.type_unique G _ _ _ _ n D t T V (original_model G P M) (normal_model G P M)
  (and_left _ _ _ A) (and_left _ _ _ B)) as E.
 eapply (sorted_unique G P n D T a i b j M (and_right _ _ _ A));apply and_intro;[|exact (and_right _ _ _ (and_right _ _ _ B))].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ B))].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact E|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition interface P n D t A C Z a i:=And (Eq Z A) (And (sorted P n D A a i) (typing P (Succ n) (Ext D Z) t C)).
Lemma interface_rename P n D t A C Z a i f:rename_formula f (interface P n D t A C Z a i)=interface (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f C) (rename_term f Z) (rename_term f a) (rename_term f i).
Proof. unfold interface;cbn [rename_formula];rewrite sorted_rename,typing_rename,binary_rename;reflexivity. Qed.
Definition lambda G P n D ann t A C Z w a i (M:derives G (conditions P))
 (L:derives G (typing P n D (Lam ann t) (Pi A C))) (RD:derives G (read P n ann w Z))
 (DA:derives G (sorted P n D ann a i)):derives G (interface P n D t A C Z a i).
Proof.
 pose (V:=normal_bound P);pose (R:=syntax_table P);pose (m:=Succ (syntax_bound P));pose (T:=normal_table P).
 pose proof (push 11 V G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 11 V G _ RD) as rr;unfold raise in rr;rewrite read_rename in rr.
 pose proof (push 11 V G _ DA) as dd;unfold raise in dd;rewrite sorted_rename in dd.
 eapply run;[|exact (ArithmeticTypingInversion.typing_invert G TLam V R m T (Succ V) n D _ (Pi A C) (normal_model G P M) L)].
 split;[|exact tt];unfold branch,raise;rewrite interface_rename.
 match goal with |-derives ?K _=>
 let rule:=constr:(ArithmeticNormalizedProgram.typing_lambda) in
 let slot:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let xs:=constr:([Var 0;Var 1;Lam (Var 2) (Var 3);Pi (Var 4) (Var 5)]) in
 let ys:=constr:([n;D;Lam ann t;Pi A C]) in
 let call:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing ys) in
 let args:=constr:(argument K rule R m T (Succ V) slot xs ys) in
 let rcl:=constr:(recursive_premise K rule R m T (Succ V) call) in
 pose proof (args 0 eq_refl (here _ _)) as en;pose proof (args 1 eq_refl (here _ _)) as ed;
 pose proof (args 2 eq_refl (here _ _)) as subj;pose proof (args 3 eq_refl (here _ _)) as obj;
 pose proof (rcl 0 slot [Var 0;Var 1;Var 2;Sort (Var 7)] ltac:(cbn;lia) eq_refl (here _ _)) as da;
 pose proof (rcl 1 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as rd;
 pose proof (rcl 2 slot [Var 0;Var 1;Var 4;Sort (Var 7)] ltac:(cbn;lia) eq_refl (here _ _)) as sd;
 pose proof (rcl 5 slot [Succ (Var 0);Ext (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as bt end.
 cbn [nth] in subj,obj;unfold up in subj,obj;rewrite binary_rename in subj,obj.
 match goal with |-derives ?K _=>
 assert (za:derives K (Eq (up 11 Z) (Var 4)));
 [eapply (ArithmeticReadbackFunctionality.readback_unique K true _ _ _ _ (up 11 n) (up 11 ann));
  [eapply (original_model _ (up_parameters 11 P));apply under;exact mm|eapply (normal_model _ (up_parameters 11 P));apply under;exact mm|
   apply under;exact rr|eapply ArithmeticFactTransport.transport;[|exact rd];
   split;[exact en|split;[eapply binary_first;exact subj|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]|];
 assert (eqgrade:derives K (Eq (Var 7) (up 11 a)));
 [eapply (ArithmeticTypingFunctionality.grade_unique K _ _ _ _ (up 11 n) (up 11 D) (up 11 ann));
  [eapply (original_model _ (up_parameters 11 P));apply under;exact mm|eapply (normal_model _ (up_parameters 11 P));apply under;exact mm|
   eapply ArithmeticFactTransport.transport;[|exact da];
   split;[exact en|split;[exact ed|split;[eapply binary_first;exact subj|split;[apply eq_reflexivity|exact tt]]]]|
   eapply and_left;apply under;exact dd]|] end.
 apply and_intro;[eapply transitivity;[exact za|eapply binary_first;exact obj]|apply and_intro].
 - apply and_intro;[|eapply and_right;apply under;exact dd].
   eapply ArithmeticFactTransport.transport;[|exact sd];split;[exact en|split;[exact ed|split;[eapply binary_first;exact obj|split;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eqgrade]|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact bt];split;[apply successor;exact en|split;[apply binary_equal;[exact ed|apply symmetry;exact za]|
   split;[eapply binary_second;exact subj|split;[eapply binary_second;exact obj|exact tt]]]].
Defined.
End ArithmeticWorkerBodyLabelledLambda.
Print Assumptions ArithmeticWorkerBodyLabelledLambda.typed_unique.
Print Assumptions ArithmeticWorkerBodyLabelledLambda.lambda.

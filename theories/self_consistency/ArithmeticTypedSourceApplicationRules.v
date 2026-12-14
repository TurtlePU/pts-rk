(** Original application typing and conversion are the two possible root rules for an application subject. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticCheckerRules ArithmeticTreeDeductions.
Module ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCheckerRules.ArithmeticCheckerRules.
Definition params (V R z D f u:term) (i:nat) :=match i with 0=>V|1=>R|2=>z|3=>D|4=>f|_=>u end.
Definition appjud (p:nat->term) T:=tj (p 2) (p 3) (binary TApp (p 4) (p 5)) T.
Definition funjud (p:nat->term) A B:=tj (p 2) (p 3) (p 4) (binary TPi A B).
Definition argjud (p:nat->term) A:=tj (p 2) (p 3) (p 5) A.
Definition eqjud (p:nat->term) A B s:=ej (p 2) (p 3) A B (unary TSort s).
Lemma ej_rename z D t u A rho : rename_term rho (ej z D t u A)=
 ej (rename_term rho z) (rename_term rho D) (rename_term rho t) (rename_term rho u) (rename_term rho A).
Proof. unfold ej;rewrite ArithmeticArgumentPruning.unary_rename,!pair_rename;reflexivity. Qed.
Lemma codes_rename xs rho : rename_term rho (codes xs)=codes (map (rename_term rho) xs).
Proof. induction xs;[reflexivity|cbn [codes map];rewrite pair_rename,IHxs;reflexivity]. Qed.
Lemma appjud_rename p T f : rename_term f (appjud p T)=appjud (fun j=>rename_term f (p j)) (rename_term f T).
Proof. unfold appjud;rewrite tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition app_key p T js A B n := And (Eq (codes [funjud p A B;argjud p A]) js)
 (And (fact (p 1) (Succ (p 0)) Substitute [Zero;p 5;B;T])
 (And (fact (p 1) (Succ (p 0)) Natural [p 2;n])
 (And (fact (p 1) (Succ (p 0)) Scope [n;A]) (fact (p 1) (Succ (p 0)) Scope [Succ n;B])))).
Definition conv_key p T js A s:=Eq (codes [appjud p A;eqjud p A T s]) js.
Definition app_keys p T js:=ArithmeticBoundedQuantifierBlocks.exists_block 3 (p 0)
 (app_key (fun j=>up 3 (p j)) (up 3 T) (up 3 js) (Var 2) (Var 1) (Var 0)).
Definition conv_keys p T js:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (p 0)
 (conv_key (fun j=>up 2 (p j)) (up 2 T) (up 2 js) (Var 1) (Var 0)).
Definition alternatives p T js:=Or (app_keys p T js) (conv_keys p T js).
Lemma app_key_rename p T js A B n f : rename_formula f (app_key p T js A B n)=
 app_key (fun j=>rename_term f (p j)) (rename_term f T) (rename_term f js) (rename_term f A) (rename_term f B) (rename_term f n).
Proof. unfold app_key,funjud,argjud;cbn [rename_formula];rewrite codes_rename,!fact_rename;cbn [map rename_term];rewrite !tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma conv_key_rename p T js A s f : rename_formula f (conv_key p T js A s)=
 conv_key (fun j=>rename_term f (p j)) (rename_term f T) (rename_term f js) (rename_term f A) (rename_term f s).
Proof. unfold conv_key,eqjud;cbn [rename_formula];rewrite codes_rename;cbn [map];rewrite appjud_rename,ej_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma app_key_subst p T js A B n f : subst_formula f (app_key p T js A B n)=
 app_key (fun j=>subst_term f (p j)) (subst_term f T) (subst_term f js) (subst_term f A) (subst_term f B) (subst_term f n).
Proof. unfold app_key;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma conv_key_subst p T js A s f : subst_formula f (conv_key p T js A s)=
 conv_key (fun j=>subst_term f (p j)) (subst_term f T) (subst_term f js) (subst_term f A) (subst_term f s).
Proof. reflexivity. Qed.
Lemma alternatives_rename p T js f : rename_formula f (alternatives p T js)=alternatives (fun j=>rename_term f (p j)) (rename_term f T) (rename_term f js).
Proof. unfold alternatives,app_keys,conv_keys;cbn [rename_formula];rewrite !block_rename,app_key_rename,conv_key_rename;
 unfold app_key,conv_key,funjud,argjud,eqjud,appjud;rewrite !up_rename;reflexivity. Qed.
Definition tj_fields G z D t A k C u B (E:derives G (Eq (tj z D t A) (tj k C u B))) :
 (derives G (Eq z k) * (derives G (Eq D C) * (derives G (Eq t u) * derives G (Eq A B))))%type.
Proof.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ E) as X.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ X) as Y.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ Y) as Z.
 repeat split;first [exact (ArithmeticPairDeductions.first _ _ _ _ _ X)|exact (ArithmeticPairDeductions.first _ _ _ _ _ Y)|
 exact (ArithmeticPairDeductions.first _ _ _ _ _ Z)|exact (ArithmeticPairDeductions.second _ _ _ _ _ Z)].
Defined.
Definition tj_equal G z D t A k C u B (HZ:derives G (Eq z k)) (HD:derives G (Eq D C))
 (HT:derives G (Eq t u)) (HA:derives G (Eq A B)) : derives G (Eq (tj z D t A) (tj k C u B)).
Proof. unfold tj,unary;repeat apply ArithmeticCallCongruence.pair_equal;first [assumption|apply eq_reflexivity]. Defined.
Definition ej_equal G z D t v A k C u w B (HZ:derives G (Eq z k)) (HD:derives G (Eq D C))
 (HT:derives G (Eq t u)) (HV:derives G (Eq v w)) (HA:derives G (Eq A B)) : derives G (Eq (ej z D t v A) (ej k C u w B)).
Proof. unfold ej,unary;repeat apply ArithmeticCallCongruence.pair_equal;first [assumption|apply eq_reflexivity]. Defined.
Definition accept_app G p r T js : branch rule_application G (p 0) (p 1) (Succ (p 0))
 (invoke Rule [r;appjud p T;js]) (alternatives p T js).
Proof.
 unfold branch;change (local_count rule_application) with 9;unfold raise;rewrite alternatives_rename.
 let args:=eval cbv [head rule_application make] in (head rule_application) in lazymatch args with invoke Rule ?args=>
 match goal with |-derives ?C _=>
 pose proof (argument C rule_application (p 1) (Succ (p 0)) Rule args [r;appjud p T;js] 1 eq_refl (here _ _)) as J;
 pose proof (argument C rule_application (p 1) (Succ (p 0)) Rule args [r;appjud p T;js] 2 eq_refl (here _ _)) as K;
 pose proof (premise C rule_application (p 1) (Succ (p 0)) (invoke Rule [r;appjud p T;js]) 0 Natural [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as N;
 pose proof (premise C rule_application (p 1) (Succ (p 0)) (invoke Rule [r;appjud p T;js]) 2 Scope [Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as SA;
 pose proof (premise C rule_application (p 1) (Succ (p 0)) (invoke Rule [r;appjud p T;js]) 3 Scope [Succ (Var 2);Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as SB;
 pose proof (premise C rule_application (p 1) (Succ (p 0)) (invoke Rule [r;appjud p T;js]) 6 Substitute [Zero;Var 7;Var 5;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as SU end end.
 cbn [nth] in J,K;change (local_count rule_application) with 9 in J,K,N,SA,SB,SU.
 unfold up in J;rewrite appjud_rename in J.
 destruct (tj_fields _ _ _ _ _ _ _ _ _ J) as [EZ [ED [ET ER]]].
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ET) as EF.
 pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ET) as EU.
 apply or_left;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>Var 2|1=>Var 5|_=>Var 4 end)).
 - intros [|[|[|i]]] H;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - rewrite app_key_subst;unfold app_key,funjud,argjud;rewrite !assign_up;apply and_intro.
   + eapply ArithmeticEquality.transitivity;[|exact K];cbn [codes];apply ArithmeticCallCongruence.pair_equal.
     * apply tj_equal;[apply symmetry;exact EZ|apply symmetry;exact ED|apply symmetry;exact EF|apply eq_reflexivity].
     * apply ArithmeticCallCongruence.pair_equal;[apply tj_equal;[apply symmetry;exact EZ|apply symmetry;exact ED|apply symmetry;exact EU|apply eq_reflexivity]|apply eq_reflexivity].
   + apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact SU];split;[apply eq_reflexivity|split;[exact EU|split;[apply eq_reflexivity|split;[exact ER|exact tt]]]]|].
     apply and_intro;[eapply two_equal;[exact EZ|apply eq_reflexivity|exact N]|apply and_intro;[exact SA|exact SB]].
Defined.
Definition accept_convert G p r T js : branch rule_conversion G (p 0) (p 1) (Succ (p 0))
 (invoke Rule [r;appjud p T;js]) (alternatives p T js).
Proof.
 unfold branch;change (local_count rule_conversion) with 9;unfold raise;rewrite alternatives_rename.
 let args:=eval cbv [head rule_conversion make] in (head rule_conversion) in lazymatch args with invoke Rule ?args=>
 match goal with |-derives ?C _=>
 pose proof (argument C rule_conversion (p 1) (Succ (p 0)) Rule args [r;appjud p T;js] 1 eq_refl (here _ _)) as J;
 pose proof (argument C rule_conversion (p 1) (Succ (p 0)) Rule args [r;appjud p T;js] 2 eq_refl (here _ _)) as K end end.
 cbn [nth] in J,K;change (local_count rule_conversion) with 9 in J,K;unfold up in J;rewrite appjud_rename in J.
 destruct (tj_fields _ _ _ _ _ _ _ _ _ J) as [EZ [ED [ET ER]]].
 apply or_right;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>Var 7|_=>Var 5 end)).
 - intros [|[|i]] H;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - rewrite conv_key_subst;unfold conv_key,appjud,eqjud;rewrite !assign_up.
   eapply ArithmeticEquality.transitivity;[|exact K];cbn [codes];apply ArithmeticCallCongruence.pair_equal.
   + apply tj_equal;[apply symmetry;exact EZ|apply symmetry;exact ED|apply symmetry;exact ET|apply eq_reflexivity].
   + apply ArithmeticCallCongruence.pair_equal;[apply ej_equal;[apply symmetry;exact EZ|apply symmetry;exact ED|apply eq_reflexivity|apply symmetry;exact ER|apply eq_reflexivity]|apply eq_reflexivity].
Defined.
Ltac impossible_rule c p r T js :=
 let J:=fresh "rule_claim" in
 unfold branch;apply false_elim;
 let args:=eval cbv [head c make] in (head c) in lazymatch args with invoke Rule ?args=>
 match goal with |-derives ?C _=>
 pose proof (argument C c (p 1) (Succ (p 0)) Rule args [r;appjud p T;js] 1 eq_refl (here _ _)) as J end end;
 cbn [nth] in J;unfold up in J;rewrite appjud_rename in J;
 first [eapply (ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|exact J]|
        eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact J]|
   let Z:=fresh "fields" in destruct (tj_fields _ _ _ _ _ _ _ _ _ J) as [_ [_ [Z _]]];
   first [eapply (ArithmeticTreeDeductions.unary_distinct _ TSort TApp);[discriminate|exact Z]|
          eapply (ArithmeticTreeDeductions.unary_distinct _ TVar TApp);[discriminate|exact Z]|
          eapply (ArithmeticTreeDeductions.unary_distinct _ TPi TApp);[discriminate|exact Z]|
          eapply (ArithmeticTreeDeductions.unary_distinct _ TLam TApp);[discriminate|exact Z]]].
Theorem invert G p r T js (MR:derives G (model (p 0) (p 1) (Succ (p 0))))
 (HR:derives G (fact (p 1) (Succ (p 0)) Rule [r;appjud p T;js])) : derives G (alternatives p T js).
Proof.
 eapply ArithmeticHornCases.checker;[|exact MR|eapply and_left;exact HR|eapply and_right;exact HR].
 split;[impossible_rule rule_empty p r T js|].
 split;[impossible_rule rule_extend p r T js|].
 split;[impossible_rule rule_sort p r T js|].
 split;[impossible_rule rule_variable p r T js|].
 split;[impossible_rule rule_product p r T js|].
 split;[impossible_rule rule_lambda p r T js|].
 split;[apply accept_app|].
 split;[apply accept_convert|].
 split;[impossible_rule rule_reflexivity p r T js|].
 split;[impossible_rule rule_symmetry p r T js|].
 split;[impossible_rule rule_transitivity p r T js|].
 split;[impossible_rule rule_beta p r T js|].
 split;[impossible_rule rule_product_equality p r T js|].
 split;[impossible_rule rule_lambda_equality p r T js|].
 split;[impossible_rule rule_application_equality p r T js|].
 split;[impossible_rule rule_equality_conversion p r T js|].
 exact tt.
Qed.
End ArithmeticTypedSourceApplicationRules.
Print Assumptions ArithmeticTypedSourceApplicationRules.invert.

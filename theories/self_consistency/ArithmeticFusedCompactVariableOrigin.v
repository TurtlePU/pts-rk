(** For a variable leaf, the actual terminal subject and classifier have
    their typing in the independent observer interpreting prefix support.
    The terminal worker may be arbitrarily larger than this observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormalOperations ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers
 ArithmeticFusedBinderAssembly ArithmeticJointApplicationAssembly ArithmeticJointEnvironment ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticSupportedEnvironmentFrame ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentInterpretation.
Module ArithmeticFusedCompactVariableOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition observers W K N:=And (conditions W) (And (conditions K) (And (conditions N)
 (And (Le (syntax_bound W) (syntax_bound N)) (And (Le (worker_bound W) (worker_bound N))
 (And (Le (syntax_bound W) (syntax_bound K)) (Le (normal_bound W) (normal_bound K))))))).
Definition leaf N r n E a i A u V:=And (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;i])
 (And (replaced N r n E (unary TVar a) u) (replaced N r n E A V)).
Definition typed K n D u V:=And (typing K n D u V) (ArithmeticHereditaryNormalSyntax.normal K n u).
Lemma observers_ren W K N f:rename_formula f (observers W K N)=observers (rename_parameters f W) (rename_parameters f K) (rename_parameters f N).
Proof. unfold observers;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Lemma leaf_ren N r n E a i A u V f:rename_formula f (leaf N r n E a i A u V)=leaf (rename_parameters f N) (rename_term f r) (rename_term f n)
 (rename_term f E) (rename_term f a) (rename_term f i) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold leaf;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,!replaced_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma typed_ren K n D u V f:rename_formula f (typed K n D u V)=typed (rename_parameters f K) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold typed;cbn [rename_formula];rewrite typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition from_entry G P W K N r k C n D E a i A u V x X (M:derives G (observers W K N)) (H:derives G (leaf N r n E a i A u V))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment W n E)) (J:derives G (ArithmeticJointEnvironment.value P W K r k C n D E i A x X)):
 derives G (typed K n D u V).
Proof.
 assert (MW:derives G (conditions W)) by (get M). assert (MK:derives G (conditions K)) by (get M). assert (MN:derives G (conditions N)) by (get M).
 pose proof (ArithmeticTypedDestinationCarriers.worker _ W N EnvGet [E;i;x] MW MN ltac:(get M) ltac:(get M) ltac:(get J)) as GN.
 pose proof (ArithmeticTypedDestinationCarriers.worker _ W N Replace [r;n;E;A;X] MW MN ltac:(get M) ltac:(get M) ltac:(get J)) as RN.
 pose proof (ArithmeticFusedBinderAssembly.functional _ N MN) as FN.
 pose proof (ArithmeticHereditaryFunctionLeaves.variable_value _ (ArithmeticFusedBinderAssembly.worker N) r n E a i x u FN ltac:(get H) GN ltac:(get H)) as EU.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N) r n E A X V FN RN ltac:(get H)) as EV.
 pose proof (ArithmeticHereditaryNormalOperations.lookup_normal G W E n i x MW NE ltac:(get J)) as NW.
 pose proof (ArithmeticJointApplicationAssembly.normal_fact _ W K ArithmeticNormalizedProgram.Normal [n;x] MW MK ltac:(get M) ltac:(get M) NW) as NK.
 assert (TY:derives G (typing K n D x X)) by (get J). apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact TY];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|split;[exact EV|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact NK];split;[apply eq_reflexivity|split;[exact EU|exact tt]].
Defined.
Definition origin G P W K N L r k C n D E a i A u V (M:derives G (observers W K N)) (H:derives G (leaf N r n E a i A u V))
 (EN:derives G (ArithmeticJointEnvironment.environment P W K L r k C n D E)) (BI:derives G (Le (Succ i) k)) (LK:derives G (lookup P C i A)):
 derives G (typed K n D u V).
Proof.
 pose proof (push 2 L G _ M) as PM;unfold raise in PM;rewrite observers_ren in PM.
 pose proof (push 2 L G _ H) as PH;unfold raise in PH;rewrite leaf_ren in PH.
 pose proof (push 2 L G _ (and_left _ _ _ (and_right _ _ _ EN))) as PE;unfold raise in PE;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in PE.
 eapply (eliminate 2 L);[|exact (ArithmeticJointEnvironment.use _ _ _ _ _ _ _ _ _ _ _ _ _ EN BI LK)].
 unfold raise;rewrite typed_ren.
 eapply (from_entry _ (up_parameters 2 P) (up_parameters 2 W) (up_parameters 2 K) (up_parameters 2 N) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D)
 (up 2 E) (up 2 a) (up 2 i) (up 2 A) _ _ (Var 1) (Var 0));[apply under;exact PM|apply under;exact PH|apply under;exact PE|apply here].
Defined.
Definition supported G S P Q W K N L r m C n D d k E l F Z a i A u V (M:derives G (observers W K N)) (H:derives G (leaf N r l Z a i A u V))
 (F0:derives G (ArithmeticSupportedEnvironmentFrame.frame S P Q K L m C n D d k E l F))
 (HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment S P Q W L r m C n D d k E l F Z))
 (BI:derives G (Le (Succ i) k)) (LK:derives G (lookup S E i A)):derives G (typed K l F u V).
Proof. eapply (origin _ S W K N L r k E l F Z a i A u V);[exact M|exact H|eapply ArithmeticSupportedEnvironmentInterpretation.environment;[exact F0|exact HE]|exact BI|exact LK]. Defined.
End ArithmeticFusedCompactVariableOrigin.
Print Assumptions ArithmeticFusedCompactVariableOrigin.supported.

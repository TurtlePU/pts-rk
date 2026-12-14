(** A flat zero-degree image that is applied again returns to proper source
    subterms. Locate the original body and dependent codomain simultaneously
    from the two previously computed worker facts and the original typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSpineHead ArithmeticFusedSpineBinder ArithmeticFusedSpineImages ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedZeroHead ArithmeticSupportedLiftResult
 ArithmeticTypedVariable ArithmeticTypingInversion ArithmeticTypedLambdaBody ArithmeticContextInsertionSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticNormalReadIdentity ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelRoot.
Module ArithmeticFusedSpineOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation shifted:=ArithmeticSupportedLiftResult.shifted.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition product A a:=BEx A (Eq (shift_term A) (Pi (shift_term a) (Var 0))).
Lemma product_ren A a g:rename_formula g (product A a)=product (rename_term g A) (rename_term g a).
Proof. unfold product,BEx;cbn [rename_formula rename_term lift_rename];rewrite !rename_shift,ArithmeticBinaryConstructors.binary_rename,rename_shift;reflexivity. Qed.
Definition product_intro G A a c (H:derives G (Eq (Pi a c) A)):derives G (product A a).
Proof. eapply (ex_intro _ _ c);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite !instantiate_shift_term,ArithmeticContextInsertionSyntax.binary_subst,instantiate_shift_term.
 apply and_intro;[eapply right_equality;[exact H|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound]|apply symmetry;exact H]. Defined.
Definition classifier G O k C a b A (M:derives G (conditions O)) (TY:derives G (typing O k C (Lam a b) A))
 (NF:derives G (normal O k (Lam a b))):derives G (product A a).
Proof.
 pose (W:=normal_bound O);pose (R:=syntax_table O);pose (d:=Succ (syntax_bound O));pose (T:=normal_table O).
 pose proof (ArithmeticFusedZeroHead.children G O ArithmeticBinaryConstructors.LamNode k a b M NF) as kids.
 pose proof (and_left _ _ _ kids) as na;change (derives G (normal O k a)) in na.
 pose proof (push 11 W G _ na) as pn;unfold raise in pn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in pn.
 pose proof (push 11 W G _ M) as pm;unfold raise in pm;rewrite conditions_rename in pm.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TLam W R d T (Succ W) k C _ A (normal_model _ _ M) TY)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite product_ren.
 match goal with |-derives ?L _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_lambda) in let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let ys:=constr:([k;C;Lam a b;A]) in let arg:=constr:(ArithmeticRelativeHornArguments.argument L rule R d T (Succ W) op [Var 0;Var 1;Lam (Var 2) (Var 3);Pi (Var 4) (Var 5)] ys) in
 pose proof (arg 0 eq_refl (here _ _)) as en;pose proof (arg 2 eq_refl (here _ _)) as et;pose proof (arg 3 eq_refl (here _ _)) as ec;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise L rule R d T (Succ W) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing ys) 1
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as rd end.
 cbn [nth] in et;unfold up in et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 eapply (product_intro _ _ _ (Var 5));eapply transitivity;[|exact ec]. apply ArithmeticBinaryConstructors.binary_equal;[|apply eq_reflexivity].
 eapply (ArithmeticNormalReadIdentity.readback_identity _ true);[eapply (normal_model _ (up_parameters 11 O));apply under;exact pm|apply under;exact pn|].
 eapply ArithmeticFactTransport.transport;[|exact rd];split;[exact en|split;[eapply ArithmeticBinaryConstructors.binary_first;exact et|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition environment O S k C n E F t A ann v U V:=And (conditions O) (And (conditions S) (And (shifted S E F)
 (And (typing O k C t A) (And (normal O k t) (And (replaced S Zero n E t (Lam ann v)) (replaced S Zero n E A (Pi U V))))))).
Definition fields O S k C n E F t A v U V a b c:=And (Eq t (Lam a b)) (And (Eq A (Pi a c)) (And (Le (Succ b) t)
 (And (Le (Succ c) A) (And (typing O (Succ k) (Ext C a) b c) (And (normal O (Succ k) b) (And (normal O (Succ k) c)
 (And (replaced S Zero n E a U) (And (replaced S Zero (Succ n) (Ext F fresh) b v) (replaced S Zero (Succ n) (Ext F fresh) c V))))))))).
Definition result O S k C n E F t A v U V:=exists_block 3 (Add t A)
 (fields (up_parameters 3 O) (up_parameters 3 S) (up 3 k) (up 3 C) (up 3 n) (up 3 E) (up 3 F) (up 3 t) (up 3 A) (up 3 v) (up 3 U) (up 3 V) (Var 2) (Var 1) (Var 0)).
Lemma env_ren O S k C n E F t A ann v U V g:rename_formula g (environment O S k C n E F t A ann v U V)=environment (rename_parameters g O) (rename_parameters g S)
 (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g E) (rename_term g F) (rename_term g t) (rename_term g A) (rename_term g ann) (rename_term g v) (rename_term g U) (rename_term g V).
Proof. unfold environment;cbn [rename_formula];rewrite !conditions_rename,ArithmeticSupportedLiftResult.shifted_rename,typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,!replaced_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma fields_ren O S k C n E F t A v U V a b c g:rename_formula g (fields O S k C n E F t A v U V a b c)=fields (rename_parameters g O) (rename_parameters g S)
 (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g E) (rename_term g F) (rename_term g t) (rename_term g A) (rename_term g v) (rename_term g U) (rename_term g V) (rename_term g a) (rename_term g b) (rename_term g c).
Proof. unfold fields;cbn [rename_formula];rewrite typing_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,!replaced_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma fields_sub O S k C n E F t A v U V a b c g:subst_formula g (fields O S k C n E F t A v U V a b c)=fields (subst_parameters g O) (subst_parameters g S)
 (subst_term g k) (subst_term g C) (subst_term g n) (subst_term g E) (subst_term g F) (subst_term g t) (subst_term g A) (subst_term g v) (subst_term g U) (subst_term g V) (subst_term g a) (subst_term g b) (subst_term g c).
Proof. unfold fields;cbn [subst_formula];rewrite typing_subst,!ArithmeticHereditaryNormalSyntax.normal_subst,!replaced_subst,!ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma result_ren O S k C n E F t A v U V g:rename_formula g (result O S k C n E F t A v U V)=result (rename_parameters g O) (rename_parameters g S)
 (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g E) (rename_term g F) (rename_term g t) (rename_term g A) (rename_term g v) (rename_term g U) (rename_term g V).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition exact_parts G O S k C n E F t A ann v U V a b c (M:derives G (environment O S k C n E F t A ann v U V))
 (ET:derives G (Eq t (Lam a b))) (EA:derives G (Eq A (Pi a c))):derives G (result O S k C n E F t A v U V).
Proof.
 assert (MO:derives G (conditions O)) by (get M).
 assert (TC:derives G (typing O k C (Lam a b) (Pi a c))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))))];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ET|split;[exact EA|exact tt]]]]. }
 assert (NT:derives G (normal O k (Lam a b))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))))];split;[apply eq_reflexivity|split;[exact ET|exact tt]]. }
 pose proof (ArithmeticWorkerBodyParallelRoot.codomain G O k C a b a c MO TC) as NC.
 pose proof (ArithmeticFusedSpineBinder.retained G O S Zero k C n E F a b c ann v U V MO ltac:(get M) ltac:(get M) TC NT) as L.
 assert (PT:derives G (replaced S Zero n E (Lam a b) (Lam ann v))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))))))];
 do 3 (split;[apply eq_reflexivity|]);split;[exact ET|split;[apply eq_reflexivity|exact tt]]. }
 assert (PA:derives G (replaced S Zero n E (Pi a c) (Pi U V))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))))))];
 do 3 (split;[apply eq_reflexivity|]);split;[exact EA|split;[apply eq_reflexivity|exact tt]]. }
 specialize (L PT PA).
 assert (B1:derives G (Le (Succ a) t)) by (eapply right_equality;[apply symmetry;exact ET|apply ArithmeticBinaryConstructors.first_bound]).
 assert (B2:derives G (Le (Succ b) t)) by (eapply right_equality;[apply symmetry;exact ET|apply ArithmeticBinaryConstructors.second_bound]).
 assert (B3:derives G (Le (Succ c) A)) by (eapply right_equality;[apply symmetry;exact EA|apply ArithmeticBinaryConstructors.second_bound]).
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>nth i [c;b;a] Zero)).
 - intros [|[|[|i]]] h;try lia;cbn [nth].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact B3|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact B2|apply ArithmeticAdditionCancellation.extend_right].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact B1|apply ArithmeticAdditionCancellation.extend_right].
 - rewrite fields_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up;unfold fields.
   do 9 (apply and_intro;[first [assumption|get L]|]);get L.
Defined.
Definition given_lambda G O S k C n E F t A ann v U V a b (M:derives G (environment O S k C n E F t A ann v U V))
 (ET:derives G (Eq t (Lam a b))):derives G (result O S k C n E F t A v U V).
Proof.
 assert (TC:derives G (typing O k C (Lam a b) A)).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))))];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ET|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (NT:derives G (normal O k (Lam a b))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))))];split;[apply eq_reflexivity|split;[exact ET|exact tt]]. }
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite env_ren in PM.
 pose proof (renaming _ _ Datatypes.S ET) as PE;cbn [rename_formula] in PE;rewrite ArithmeticBinaryConstructors.binary_rename in PE.
 eapply ex_elim;[exact (classifier _ O k C a b A ltac:(get M) TC NT)|]. unfold shift_formula;rewrite result_ren.
 eapply (exact_parts _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S S) (shift_term k) (shift_term C) (shift_term n) (shift_term E) (shift_term F) (shift_term t) (shift_term A) (shift_term ann) (shift_term v) (shift_term U) (shift_term V) (shift_term a) (shift_term b) (Var 0));[apply under;exact PM|apply under;exact PE|eapply and_right;apply here].
Defined.
Definition root G O S K w k C n E F t A ann v U V (M:derives G (environment O S k C n E F t A ann v U V))
 (R:derives G (ArithmeticFusedSpineHead.room S K w)) (D:derives G (ArithmeticFusedRankOneEnvironmentReplay.inputs S w n k E))
 (H:derives G (ArithmeticFusedSpineImages.images K k E)):derives G (result O S k C n E F t A v U V).
Proof.
 pose proof (push 2 t G _ M) as PM;unfold raise in PM;rewrite env_ren in PM.
 eapply (eliminate 2 t);[|exact (ArithmeticFusedSpineHead.original G S K w k n E t ann v R D H ltac:(get M))].
 unfold raise;rewrite result_ren. eapply (given_lambda _ (up_parameters 2 O) (up_parameters 2 S) (up 2 k) (up 2 C) (up 2 n) (up 2 E) (up 2 F) (up 2 t) (up 2 A) (up 2 ann) (up 2 v) (up 2 U) (up 2 V) (Var 1) (Var 0));[apply under;exact PM|apply here].
Defined.
End ArithmeticFusedSpineOrigin.
Print Assumptions ArithmeticFusedSpineOrigin.root.

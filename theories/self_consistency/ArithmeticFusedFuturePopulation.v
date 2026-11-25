(** The ordinary joint worker packets pay for both depth-indexed operational
    histories. Only one inhabited context at each intermediate depth is
    needed, independently of the actual future context eventually queried. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitSubstitution ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticTypedReplacementSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureInduction ArithmeticFusedFutureSibling.
Module ArithmeticFusedFuturePopulation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation kr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation ku:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation nu:=ArithmeticHereditaryNormalSetup.up_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation lu:=ArithmeticOffsetEnvironmentSetup.up_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation amount:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation prefix:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation mapenv:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation kw:=ArithmeticHereditaryNaturalitySetup.worker_bound.
Local Abbreviation kt:=ArithmeticHereditaryNaturalitySetup.worker_table.
Local Abbreviation av:=ArithmeticFusedFutureInduction.available.
Local Abbreviation box:=ArithmeticFusedFutureInduction.box.
Local Abbreviation call:=ArithmeticFusedFutureInduction.at_depth.
Local Abbreviation packet:=ArithmeticFusedFutureSibling.packet.
Local Abbreviation worlds:=ArithmeticFusedFutureSibling.worlds.
Local Abbreviation st:=ArithmeticFusedFutureInduction.start.
Local Abbreviation future:=ArithmeticFusedFutureTyping.all_prefixes.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition context_at P n D d:=BEx (seed P) (prefix (pr Datatypes.S P) (shift_term n) (shift_term D) (shift_term d) (Var 0)).
Definition populated P n D:=BAll (amount P) (context_at (pr Datatypes.S P) (shift_term n) (shift_term D) (Var 0)).
Lemma context_at_ren P n D d g:rename_formula g (context_at P n D d)=context_at (pr g P) (rename_term g n) (rename_term g D) (rename_term g d).
Proof. unfold context_at,BEx;cbn [rename_formula rename_term];rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Local Lemma liftP P g:ArithmeticTypingOffsetParameters.subst_parameters (lift_subst g) (pr Datatypes.S P)=pr Datatypes.S (ArithmeticTypingOffsetParameters.subst_parameters g P).
Proof. exact (ArithmeticTypingOffsetParameters.up_parameters_subst 1 P g). Qed.
Lemma context_at_sub P n D d g:subst_formula g (context_at P n D d)=context_at (ArithmeticTypingOffsetParameters.subst_parameters g P) (subst_term g n) (subst_term g D) (subst_term g d).
Proof. unfold context_at,BEx;cbn [subst_formula subst_term];rewrite ArithmeticTypedOffsetPrefix.state_subst,
 liftP;cbn [subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma populated_ren P n D g:rename_formula g (populated P n D)=populated (pr g P) (rename_term g n) (rename_term g D).
Proof. unfold populated,BAll;cbn [rename_formula rename_term];rewrite context_at_ren,ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Definition present G P n D d (R:derives G (populated P n D)) (B:derives G (Le d (amount P))):derives G (context_at P n D d).
Proof. pose proof (all_elim G _ d R) as T;unfold inst in T;cbn [subst_formula subst_term replace_zero] in T;rewrite context_at_sub,ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in T;exact (imp_elim _ _ _ T B). Defined.
Definition pack G K L r n E t d F y (M:derives G (mapenv L d E F)) (R:derives G (ArithmeticFusedFutureNaturality.run K r (Add n d) F t y)):derives G (call K L r n E t d).
Proof.
 pose (v:=fun i=>match i with 0=>y|_=>F end). unfold call;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ v).
 - intros [|[|i]] Hi;cbn [v];try lia.
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;Add n d;F;t;y] 4 R)|apply ArithmeticAdditionCancellation.extend_right].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [d;E;F] 2 M)|apply ArithmeticDigitBounds.extend_left].
 - rewrite ArithmeticFusedFutureInduction.observed_sub,ArithmeticHereditaryNaturalitySetup.parameters_assign,ArithmeticOffsetEnvironmentSetup.parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term];apply and_intro;assumption.
Defined.
Definition both K L r n E t A d:=And (call K L r n E t d) (call K L r n E A d).
Lemma both_ren K L r n E t A d g:rename_formula g (both K L r n E t A d)=both (kr g K) (lr g L) (rename_term g r) (rename_term g n) (rename_term g E)
 (rename_term g t) (rename_term g A) (rename_term g d).
Proof. unfold both;cbn [rename_formula];rewrite !ArithmeticFusedFutureInduction.at_ren;reflexivity. Qed.
Definition runs G K L O J B r k C n E t A d X F (M:derives G (mapenv L d E F))
 (R:derives G (ArithmeticTypedReplacementSyntax.result O J B (kw K) (kt K) r k C (Add n d) X F t A)):derives G (both K L r n E t A d).
Proof. pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite ArithmeticOffsetEnvironmentSyntax.mapped_rename in PM.
 eapply (eliminate 2 B);[|exact R];unfold raise;rewrite both_ren.
 apply and_intro;[eapply (pack _ (ku 2 K) (lu 2 L) _ _ _ _ _ (up 2 F) (Var 1));[apply under;exact PM|eapply and_left;apply here]|
 eapply (pack _ (ku 2 K) (lu 2 L) _ _ _ _ _ (up 2 F) (Var 0));[apply under;exact PM|eapply and_left;eapply and_right;apply here]]. Defined.
Definition one G K L O J B r k C n E t A d X (R:derives G (packet K L O J B r k C n E t A d X)):derives G (both K L r n E t A d).
Proof. eapply ex_elim;[exact R|];unfold shift_formula;rewrite both_ren;eapply (runs _ (kr Datatypes.S K) (lr Datatypes.S L) (nr Datatypes.S O) (nr Datatypes.S J) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (shift_term n) (shift_term E) (shift_term t) (shift_term A) (shift_term d) (shift_term X) (Var 0));
 [eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here]. Defined.
Definition witness G K L P O J B r k C n D E t A d (R:derives G (worlds K L P O J B r k C n D E t A)) (H:derives G (context_at P n D d))
 (B0:derives G (Le d (amount P))):derives G (both K L r n E t A d).
Proof.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite ArithmeticFusedFutureSibling.worlds_ren in PR.
 pose proof (renaming _ _ Datatypes.S B0) as PB.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite both_ren.
 eapply (one _ (kr Datatypes.S K) (lr Datatypes.S L) (nr Datatypes.S O) (nr Datatypes.S J) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (shift_term n) (shift_term E) (shift_term t) (shift_term A) (shift_term d) (Var 0)).
 eapply (ArithmeticFusedFutureSibling.use_world _ _ _ (pr Datatypes.S P) _ _ _ _ _ _ _ (shift_term D));[apply under;exact PR|].
 apply and_intro;[apply under;exact PB|apply and_intro;[eapply and_left;apply here|eapply and_right;apply here]].
Defined.
Definition histories G K L P O J B r k C n D E t A (R:derives G (worlds K L P O J B r k C n D E t A)) (H:derives G (populated P n D)):
 derives G (And (av K L (amount P) r n E t) (av K L (amount P) r n E A)).
Proof. pose proof (renaming _ _ Datatypes.S R) as PR;rewrite ArithmeticFusedFutureSibling.worlds_ren in PR.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite populated_ren in PH.
 assert (Z:derives (Le (Var 0) (shift_term (amount P))::map (rename_formula Datatypes.S) G) (both (kr Datatypes.S K) (lr Datatypes.S L) (shift_term r) (shift_term n) (shift_term E) (shift_term t) (shift_term A) (Var 0))).
 { eapply (witness _ (kr Datatypes.S K) (lr Datatypes.S L) (pr Datatypes.S P) (nr Datatypes.S O) (nr Datatypes.S J) (shift_term B) _ (shift_term k) (shift_term C) _ (shift_term D));
   [apply under;exact PR|eapply present;[apply under;exact PH|apply here]|apply here]. }
 apply and_intro;apply all_intro,imp_intro;[eapply and_left;exact Z|eapply and_right;exact Z].
Defined.
Definition from_children G K L P O J B r k C n D E t A s a (S:derives G (st K L P (amount P) r n E t s)) (T:derives G (st K L P (amount P) r n E A a))
 (R:derives G (worlds K L P O J B r k C n D E t A)) (H:derives G (populated P n D)):derives G (future P J n D s a).
Proof. pose proof (histories _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R H) as X.
 eapply (ArithmeticFusedFutureSibling.promise _ K L P O J B r k C n D E t A s a);[apply and_intro;[exact S|eapply and_left;exact X]|apply and_intro;[exact T|eapply and_right;exact X]|exact R]. Defined.
End ArithmeticFusedFuturePopulation.
Print Assumptions ArithmeticFusedFuturePopulation.histories.
Print Assumptions ArithmeticFusedFuturePopulation.from_children.

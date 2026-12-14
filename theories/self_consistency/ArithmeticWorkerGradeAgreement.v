(** Independent finite workers observing the same inputs at any successful grades agree on the result. EA constructs the common observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticRememberedInvariant ArithmeticFiniteSets.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeInputs ArithmeticWorkerGradeTransport ArithmeticOrderDifference ArithmeticFactTransport ArithmeticWorkerBodySiblingOrigin ArithmeticHereditaryFunctionality ArithmeticTypedEnvironmentSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeReentry ArithmeticFusedZeroModelChoice ArithmeticTypedModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice.
Module ArithmeticWorkerGradeAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticWorkerGradeSyntax.ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticWorkerGradeInputs.ArithmeticWorkerGradeInputs.
Definition price:=ArithmeticTermTowerBounds.height (ceiling (Var 0) (Var 1)).
Lemma ceiling_subst W d f:subst_term f (ceiling W d)=ceiling (subst_term f W) (subst_term f d).
Proof. unfold ceiling,shifted;rewrite label_subst;reflexivity. Qed.
Definition bound G W d w (B:derives G (Le W w)) (D:derives G (Le d w)):derives G (Le (ceiling W d) (ArithmeticTermTowerBounds.iterate price w)).
Proof. eapply ArithmeticFusedZeroBinderPrice.two;[exact ceiling_subst|reflexivity|exact B|exact D]. Defined.
Definition joint P Q q r:=Add (Add (ceiling (worker_bound P) (Add q r)) (ceiling (worker_bound Q) (Add q r))) (Add (syntax_bound P) (syntax_bound Q)).
Lemma joint_rename P Q q r f:rename_term f (joint P Q q r)=joint (rename_parameters f P) (rename_parameters f Q) (rename_term f q) (rename_term f r).
Proof. unfold joint;cbn [rename_term];rewrite !ceiling_rename;reflexivity. Qed.
Definition sides G P Q N q r (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (MN:derives G (conditions N))
 (W:derives G (Le (joint P Q q r) (worker_bound N))) (S:derives G (Le (joint P Q q r) (syntax_bound N))):
 (derives G (setup P N (Add q r))*derives G (setup Q N (Add q r)))%type.
Proof.
 Local Ltac make_side M MN := apply and_intro;[exact M|apply and_intro;[exact MN|apply and_intro]].
 split;[make_side MP MN|make_side MQ MN].
 - eapply transitive;[|exact S];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|exact W];eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|exact S];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[|exact W];eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticDigitBounds.extend_left.
Defined.
Inductive task:=replacement|application|substitution.
Definition operation j:=match j with replacement=>Replace|application=>Apply|substitution=>SubstituteForm end.
Definition inputs j (a:nat->term) v:=match j with replacement|application=>[a 0;a 1;a 2;v]|substitution=>[a 0;a 1;a 2;a 3;v] end.
Definition observation M j r a v:=fact (worker_table M) (Succ (worker_bound M)) (slot (operation j)) (r::inputs j a v).
Lemma observation_rename M j r a v f:rename_formula f (observation M j r a v)=observation (rename_parameters f M) j (rename_term f r) (fun i=>rename_term f (a i)) (rename_term f v).
Proof. unfold observation;rewrite fact_rename;destruct j;reflexivity. Qed.
Definition compare G P Q N j q r a v w (K:derives G (setup P N (Add q r))) (D:derives G (setup Q N (Add q r)))
 (H:derives G (observation P j q a v)) (I:derives G (observation Q j r a w)):derives G (Eq v w).
Proof.
 assert (E:ranked (operation j)=true) by (destruct j;reflexivity).
 pose proof (ArithmeticWorkerGradeReentry.at_least G P N (operation j) q (Add q r) (inputs j a v) E K (ArithmeticAdditionCancellation.extend_right G q r) H) as L.
 pose proof (ArithmeticWorkerGradeReentry.at_least G Q N (operation j) r (Add q r) (inputs j a w) E D (ArithmeticDigitBounds.extend_left G q r) I) as R.
 pose proof (ArithmeticWorkerBodySiblingOrigin.functional G N (and_left _ _ _ (and_right _ _ _ K))) as M.
 destruct j;first [eapply (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticWorkerBodySiblingOrigin.frame N));[exact M|exact L|exact R]
 |eapply (ArithmeticHereditaryFunctionality.apply_unique G (ArithmeticWorkerBodySiblingOrigin.frame N));[exact M|exact L|exact R]
 |eapply (ArithmeticHereditaryFunctionality.substitute_unique G (ArithmeticWorkerBodySiblingOrigin.frame N));[exact M|exact L|exact R]].
Defined.
Theorem agree G P Q j q r a v w (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (H:derives G (observation P j q a v)) (I:derives G (observation Q j r a w)):derives G (Eq v w).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (joint P Q q r));intros J f m R V T A K B.
 pose proof (m _ MP) as MP1;rewrite conditions_rename in MP1;pose proof (m _ MQ) as MQ1;rewrite conditions_rename in MQ1.
 pose proof (m _ H) as H1;rewrite observation_rename in H1;pose proof (m _ I) as I1;rewrite observation_rename in I1.
 rewrite joint_rename in K;pose proof (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ K) as MN.
 destruct (sides _ _ _ _ (rename_term f q) (rename_term f r) MP1 MQ1 MN (reflexive _ _) (ArithmeticTypedModelSyntax.syntax_cover _ _)) as [F S].
 exact (compare _ _ _ _ _ _ _ _ _ _ F S H1 I1).
Qed.
End ArithmeticWorkerGradeAgreement.
Compute ArithmeticWorkerGradeAgreement.price.
Print Assumptions ArithmeticWorkerGradeAgreement.bound.
Print Assumptions ArithmeticWorkerGradeAgreement.agree.

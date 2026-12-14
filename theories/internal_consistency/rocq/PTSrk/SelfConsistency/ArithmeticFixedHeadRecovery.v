(** Fixed-destination HeadPath recovery; construct and eliminate both enlarged source models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadPathDataBounds ArithmeticTermTowerBounds ArithmeticWeakPruningBounds ArithmeticWeakPruningSyntax ArithmeticBoundedWeakRecovery ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStrongInduction ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoverySyntax ArithmeticHeadPathComposition ArithmeticStandardPrependCore ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticNormalizedFacts ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoveryPrefix.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecovery ArithmeticHeadRecoveryConditions ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedModelExistence ArithmeticNormalizedProgram.
Module ArithmeticFixedHeadRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticHeadRecoverySyntax.ArithmeticHeadRecoverySyntax
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition inputs (f:nat->term):=
 And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (model (f 6) (f 7) (Succ (f 6)))
 (And (ArithmeticNormalizedFacts.model (f 8) (f 7) (Succ (f 6)) (f 9) (Succ (f 8)))
 (And (ArithmeticHeadPathProgram.model (f 10) (f 9) (Succ (f 8)) (f 11))
 (And (Le (ArithmeticBoundedWeakRecovery.original_bound (data (f 12) (f 13) (f 14))) (f 6))
 (And (Le (ArithmeticBoundedWeakRecovery.normal_bound (data (f 12) (f 13) (f 14))) (f 8))
 (And (Le (head_limit (data (f 12) (f 13) (f 14)) (f 14)) (f 10))
 (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 13])
 (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) (f 14) (f 15))))))))))).
Definition output (f:nat->term):=ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) (f 13) (f 14) (f 15).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula rename_term];rewrite !ArithmeticCheckerFacts.model_rename,!ArithmeticNormalizedFacts.model_rename,!ArithmeticHeadPathProgram.model_rename,ArithmeticBoundedWeakRecovery.original_bound_rename,ArithmeticBoundedWeakRecovery.normal_bound_rename,head_limit_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticHeadPathProgram.fact_rename,!data_rename;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. apply ArithmeticHeadPathProgram.fact_rename. Qed.
Definition normal_carrier (f:nat->term):=Add (f 2) (f 4).
Definition path_carrier f:=ArithmeticStandardBounds.limit (normal_carrier f).
Definition normal f TT:=ArithmeticNormalizedFacts.model (normal_carrier f) (f 1) (Succ (f 0)) TT (Succ (normal_carrier f)).
Definition path f TT HH:=ArithmeticHeadPathProgram.model (path_carrier f) TT (Succ (normal_carrier f)) HH.
Lemma normal_carrier_rename f rho : rename_term rho (normal_carrier f)=normal_carrier (fun i=>rename_term rho (f i)).
Proof. reflexivity. Qed.
Lemma path_carrier_rename f rho : rename_term rho (path_carrier f)=path_carrier (fun i=>rename_term rho (f i)).
Proof. unfold path_carrier;rewrite ArithmeticStandardBounds.limit_rename,normal_carrier_rename;reflexivity. Qed.
Lemma normal_rename f TT rho : rename_formula rho (normal f TT)=normal (fun i=>rename_term rho (f i))(rename_term rho TT).
Proof. unfold normal;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite !normal_carrier_rename;reflexivity. Qed.
Lemma path_rename f TT HH rho : rename_formula rho (path f TT HH)=path (fun i=>rename_term rho (f i))(rename_term rho TT)(rename_term rho HH).
Proof. unfold path;rewrite ArithmeticHeadPathProgram.model_rename;cbn [rename_term];rewrite path_carrier_rename,normal_carrier_rename;reflexivity. Qed.
Definition old_normal_cover G f : derives G (Le (f 2) (normal_carrier f)).
Proof. apply extend_right. Defined.
Definition old_path_cover G f : derives G (Le (f 4) (path_carrier f)).
Proof. eapply transitive;[apply extend_left|apply ArithmeticStandardBounds.source_cover,reflexive]. Defined.
Definition path_field G f i (HF:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) (f 14) (f 15))) :
 derives G (Le (nth i [f 12;f 13;f 14;f 15] Zero) (normal_carrier f)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (f 5) (Succ (f 4)) Context [f 12;f 13;f 14;f 15] i HF)|apply extend_left]. Defined.
Definition with_models G f TT HH (HI:derives G (inputs f))
 (MX:derives G (normal f TT)) (MY:derives G (path f TT HH)) : derives G (output f).
Proof.
 assert (MR:derives G (model (f 0) (f 1) (Succ (f 0)))) by (eapply and_left;do 0 eapply and_right;exact HI).
 assert (MN:derives G (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))) by (eapply and_left;do 1 eapply and_right;exact HI).
 assert (MH:derives G (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))) by (eapply and_left;do 2 eapply and_right;exact HI).
 assert (MU:derives G (model (f 6) (f 7) (Succ (f 6)))) by (eapply and_left;do 3 eapply and_right;exact HI).
 assert (MQ:derives G (ArithmeticNormalizedFacts.model (f 8) (f 7) (Succ (f 6)) (f 9) (Succ (f 8)))) by (eapply and_left;do 4 eapply and_right;exact HI).
 assert (MD:derives G (ArithmeticHeadPathProgram.model (f 10) (f 9) (Succ (f 8)) (f 11))) by (eapply and_left;do 5 eapply and_right;exact HI).
 assert (CW:derives G (Le (ArithmeticBoundedWeakRecovery.original_bound (data (f 12) (f 13) (f 14))) (f 6))) by (eapply and_left;do 6 eapply and_right;exact HI).
 assert (CZ:derives G (Le (ArithmeticBoundedWeakRecovery.normal_bound (data (f 12) (f 13) (f 14))) (f 8))) by (eapply and_left;do 7 eapply and_right;exact HI).
 assert (CV:derives G (Le (head_limit (data (f 12) (f 13) (f 14)) (f 14)) (f 10))) by (eapply and_left;do 8 eapply and_right;exact HI).
 assert (HS:derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13])) by (eapply and_left;do 9 eapply and_right;exact HI).
 assert (HF:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) (f 14) (f 15))) by (do 10 eapply and_right;exact HI).
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticNormalizedProgram.program
 (f 2) (normal_carrier f) (f 1) (Succ (f 0)) (f 1) (Succ (f 0)) (f 3) TT
 (old_normal_cover G f) (reflexive G _)
 (ArithmeticModelCarrier.original_included G _ _ _ _ (reflexive G _) MR MR) MN MX) as IX.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticHeadPathProgram.program
 (f 4) (path_carrier f) (f 3) (Succ (f 2)) TT (Succ (normal_carrier f)) (f 5) HH
 (old_path_cover G f) (successor_monotone G _ _ (old_normal_cover G f)) IX MH MY) as IY.
 assert (PATH:derives G (ArithmeticHeadPathProgram.fact (path_carrier f) HH (f 12) (f 13) (f 14) (f 15))).
 { apply and_intro.
 - eapply transitive;[eapply and_left;exact HF|apply successor_monotone,old_path_cover].
 - eapply ArithmeticPositiveMonotonicity.use_included;[exact IY|eapply and_left;exact HF|eapply and_right;exact HF]. }
 assert (ID:derives G (ArithmeticHeadPathProgram.fact (path_carrier f) HH (f 12) (f 13) Zero (f 13))).
 { eapply ArithmeticHeadPathProgram.identity;[exact MY|].
 eapply ArithmeticStandardBounds.head_bound;[apply reflexive|exact (path_field G f 0 HF)|exact (path_field G f 1 HF)|apply zero|exact (path_field G f 1 HF)]. }
 pose (g:=fun z=>match z with 2=>normal_carrier f|3=>TT|4=>path_carrier f|5=>HH|_=>f z end).
 assert (COND:derives G (ArithmeticHeadRecoveryConditions.conditions g)).
 { unfold ArithmeticHeadRecoveryConditions.conditions;cbn [g].
 apply and_intro;[exact MR|apply and_intro;[exact MX|apply and_intro;[exact MY|apply and_intro;[exact MU|apply and_intro;[exact MQ|apply and_intro;[exact MD|]]]]]].
 apply and_intro;[apply reflexive|apply and_intro;[exact (path_field G f 2 HF)|apply and_intro;[exact CW|apply and_intro;[exact CZ|apply and_intro;[exact CV|apply and_intro;[exact HS|]]]]]].
 eapply ArithmeticHeadRecoveryPrefix.endpoint_bound;[exact MR|exact MN|exact MH|exact HS|exact HF|apply reflexive]. }
 eapply (ArithmeticHeadRecovery.recover G g (f 13) (f 14) Zero);[exact COND|exact PATH|exact ID|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive].
Defined.
Definition after_normal G f TT (HI:derives G (inputs f)) (MX:derives G (normal f TT)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MX) as PX;rewrite normal_rename in PX.
 pose proof (ArithmeticHeadPathProgram.exists_model G (path_carrier f) TT (Succ (normal_carrier f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite path_carrier_rename,normal_carrier_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (with_models _ (fun i=>shift_term (f i)) (shift_term TT) (Var 0));[relax PI|relax PX|eapply and_right;apply here].
Defined.
Definition recover G f (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (normal_carrier f) (f 1) (Succ (f 0)) (Succ (normal_carrier f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !normal_carrier_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_normal _ (fun i=>shift_term (f i)) (Var 0));[relax PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 16 (Imp (inputs (fun z=>Var (15-z))) (output (fun z=>Var (15-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 16 apply all_intro;apply imp_intro,recover,here. Defined.
Definition fixed G B R N T P H W U Z Q V D n t j u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (MD:derives G (ArithmeticHeadPathProgram.model V Q (Succ Z) D))
 (CW:derives G (Le (ArithmeticBoundedWeakRecovery.original_bound (data n t j)) W))
 (CZ:derives G (Le (ArithmeticBoundedWeakRecovery.normal_bound (data n t j)) Z))
 (CV:derives G (Le (head_limit (data n t j) j) V))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) :
 derives G (ArithmeticHeadPathProgram.fact V D n t j u).
Proof.
 eapply (recover G (fun z=>match z with 0=>B|1=>R|2=>N|3=>T|4=>P|5=>H|6=>W|7=>U|8=>Z|9=>Q|10=>V|11=>D|12=>n|13=>t|14=>j|_=>u end)).
 apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MH|apply and_intro;[exact MU|apply and_intro;[exact MQ|apply and_intro;[exact MD|]]]]]].
 apply and_intro;[exact CW|apply and_intro;[exact CZ|apply and_intro;[exact CV|apply and_intro;[exact HS|exact HF]]]].
Defined.
End ArithmeticFixedHeadRecovery.
Print Assumptions ArithmeticFixedHeadRecovery.closed.
Print Assumptions ArithmeticFixedHeadRecovery.fixed.

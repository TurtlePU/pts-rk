(** Prefix extension and bounded recovery into one fixed destination path model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadPathDataBounds ArithmeticTermTowerBounds ArithmeticWeakPruningBounds ArithmeticWeakPruningSyntax ArithmeticBoundedWeakRecovery ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStrongInduction ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoverySyntax ArithmeticHeadPathComposition ArithmeticStandardPrependCore ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticNormalizedFacts ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds.
Module ArithmeticHeadRecoveryPrefix.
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
Definition endpoint_bound G B R N T P H n root J k s
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (HS:derives G (fact R (Succ B) Scope [n;root]))
 (HP:derives G (ArithmeticHeadPathProgram.fact P H n root k s))
 (HK:derives G (Le k J)) : derives G (Le s (data n root J)).
Proof.
 eapply ArithmeticHeadPathDataBounds.path_bound;[exact MR|exact MN|exact MH|exact HS|exact HP|apply n_seed|apply t_seed|].
 eapply transitive;[exact HK|apply j_seed].
Defined.
Definition next_count G k i J (HK:derives G (Le (Add k (Succ i)) J)) : derives G (Le (Add (Succ k) i) J).
Proof.
 eapply left_equality;[|exact HK].
 eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
Defined.
Definition extend_prefix G N T P H n root k t i w s J
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (CP:derives G (Le (ArithmeticStandardBounds.limit N) P))
 (JN:derives G (Le J N))
 (HP:derives G (ArithmeticHeadPathProgram.fact P H n root k t))
 (HW:derives G (ArithmeticWeakPruningSyntax.weak N T n t w s))
 (HK:derives G (Le (Add k (Succ i)) J)) : derives G (ArithmeticHeadPathProgram.fact P H n root (Succ k) s).
Proof.
 pose proof (ArithmeticStandardPrependCore.weak_field G N T n t w s 0 HW) as BN.
 pose proof (ArithmeticStandardPrependCore.weak_field G N T n t w s 3 HW) as BS.
 assert (COUNT:derives G (Le (Add k (Succ Zero)) N)).
 { eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,successor_monotone,zero|eapply transitive;[exact HK|exact JN]]. }
 assert (ONE:derives G (Le (Succ Zero) N)) by (eapply transitive;[apply extend_left|exact COUNT]).
 assert (ID:derives G (ArithmeticHeadPathProgram.fact P H n s Zero s)).
 { eapply ArithmeticHeadPathProgram.identity;[exact MH|eapply ArithmeticStandardBounds.head_bound;[exact CP|exact BN|exact BS|apply zero|exact BS]]. }
 pose proof (ArithmeticStandardPrependCore.path_step G N T P H n t w s Zero s MH CP HW ID ONE BS) as SINGLE.
 pose proof (ArithmeticHeadPathComposition.append G N T P H P H k n root t (Succ Zero) s MH MH CP CP HP SINGLE COUNT BS) as PATH.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticExponentLaws.addition_one|apply eq_reflexivity|exact PATH].
Defined.
Definition raw_cover G A J V (HC:derives G (Le (head_limit A J) V)) : derives G (Le A V).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [A;A;J;A] 0)|eapply transitive;[apply extend_left|exact HC]]. Defined.
Definition prepend_witness G Z Q V D A J n t i u s w
 (MD:derives G (ArithmeticHeadPathProgram.model V Q (Succ Z) D))
 (CV:derives G (Le (head_limit A J) V))
 (BN:derives G (Le n A)) (BT:derives G (Le t A)) (BU:derives G (Le u A)) (BS:derives G (Le s A))
 (BI:derives G (Le (Succ i) J))
 (HP:derives G (ArithmeticHeadPathProgram.fact V D n s i u))
 (BW:derives G (Le w (ArithmeticWeakPruningBounds.data A)))
 (HW:derives G (ArithmeticWeakPruningSyntax.witness Z Q n t s w)) :
 derives G (ArithmeticHeadPathProgram.fact V D n t (Succ i) u).
Proof.
 eapply ArithmeticHeadPathProgram.step;[exact MD|exact HP|eapply and_right;exact HW|
 eapply certificate_cover;[exact CV|exact BW]|eapply transitive;[exact BS|eapply raw_cover;exact CV]|
 eapply head_cover;[exact CV|exact BN|exact BT|exact BI|exact BU]].
Defined.
Definition prepend_result G Z Q V D A J n t i u s
 (MD:derives G (ArithmeticHeadPathProgram.model V Q (Succ Z) D))
 (CV:derives G (Le (head_limit A J) V))
 (BN:derives G (Le n A)) (BT:derives G (Le t A)) (BU:derives G (Le u A)) (BS:derives G (Le s A))
 (BI:derives G (Le (Succ i) J))
 (HP:derives G (ArithmeticHeadPathProgram.fact V D n s i u))
 (HR:derives G (ArithmeticWeakPruningSyntax.result Z Q A n t s)) :
 derives G (ArithmeticHeadPathProgram.fact V D n t (Succ i) u).
Proof.
 pose proof (renaming _ _ Datatypes.S MD) as PMD;cbn [rename_formula] in PMD;rewrite ArithmeticHeadPathProgram.model_rename in PMD;cbn [rename_term] in PMD.
 pose proof (renaming _ _ Datatypes.S CV) as PCV;cbn [rename_formula] in PCV;rewrite head_limit_rename in PCV;cbn [rename_term] in PCV.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;cbn [rename_term] in PBU.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [rename_term] in PBS.
 pose proof (renaming _ _ Datatypes.S BI) as PBI;cbn [rename_formula] in PBI;cbn [rename_term] in PBI.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;cbn [rename_formula] in PHP;rewrite ArithmeticHeadPathProgram.fact_rename in PHP;cbn [rename_term] in PHP.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 eapply prepend_witness with (w:=Var 0);[relax PMD|relax PCV|relax PBN|relax PBT|relax PBU|relax PBS|relax PBI|relax PHP| |].
 - rewrite <-ArithmeticWeakPruningBounds.data_rename;eapply and_left;apply here.
 - eapply and_right;apply here.
Defined.
End ArithmeticHeadRecoveryPrefix.
Print Assumptions ArithmeticHeadRecoveryPrefix.endpoint_bound.
Print Assumptions ArithmeticHeadRecoveryPrefix.extend_prefix.
Print Assumptions ArithmeticHeadRecoveryPrefix.prepend_result.

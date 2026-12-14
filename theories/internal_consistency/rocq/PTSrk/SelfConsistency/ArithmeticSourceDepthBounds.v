(** The source environment code pays for all accumulated lifts. This is an
    arithmetic consequence of the state and literal source EnvScope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticExponentLaws ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticWorkerEnvironmentState
 ArithmeticEnvironmentLength ArithmeticEnvironmentLiftBudget ArithmeticIteratedEnvironmentCode ArithmeticSourceDepthState.
Module ArithmeticSourceDepthBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticSourceDepthState.ArithmeticSourceDepthState.
Definition depth_bound G d k L (DK:derives G (Le d (Succ k))) (HK:derives G (Le (Exp k) L)) :
 derives G (Le (Exp d) (Add L L)).
Proof.
 eapply transitive;[apply ArithmeticExponentLaws.monotone;exact DK|].
 eapply left_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 apply ArithmeticAdditionOrder.monotone;exact HK.
Defined.
Definition point_bound G P e k F d h l E L (MP:derives G (conditions P))
 (HP:derives G (point P e k F d h l E)) (HK:derives G (Le (Exp k) L)) :
 derives G (envelope (ArithmeticEnvironmentLiftBudget.polynomial e (Add L L)) F).
Proof.
 eapply ArithmeticIteratedEnvironmentCode.polynomial_bound;
 [exact MP|eapply and_left;do 3 eapply and_right;exact HP|
  eapply and_left;do 2 eapply and_right;exact HP|
  eapply and_left;exact HP|do 4 eapply and_right;exact HP|].
 eapply depth_bound;[eapply and_left;eapply and_right;exact HP|exact HK].
Defined.
Definition state_bound G P e k F L (MP:derives G (conditions P))
 (HS:derives G (state P e k F)) (HK:derives G (Le (Exp k) L)) :
 derives G (envelope (ArithmeticEnvironmentLiftBudget.polynomial e (Add L L)) F).
Proof.
 pose proof (push 4 (witness_bound P) G _ MP) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (witness_bound P) G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 unfold state in HS;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HS].
 unfold raise;rewrite envelope_rename,ArithmeticEnvironmentLiftBudget.polynomial_rename;cbn [rename_term].
 eapply point_bound;[relax PM|apply here|relax PK].
Defined.
Definition from_source G P e k F L B W R T n E (MP:derives G (conditions P))
 (HS:derives G (state P e k F))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.EnvScope [n;k;E]))
 (BE:derives G (Le E (Exp L))) :
 derives G (envelope (ArithmeticEnvironmentLiftBudget.polynomial e (Add L L)) F).
Proof. eapply state_bound;[exact MP|exact HS|exact (ArithmeticEnvironmentLength.logarithmic G B W R T n k E L MW SE BE)]. Defined.
Definition forget G P e k F n (HS:derives G (state P e k F)) (KN:derives G (Le k n)) :
 derives G (ArithmeticWorkerEnvironmentState.state P n F).
Proof.
 pose proof (push 4 (witness_bound P) G _ KN) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 unfold state in HS;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HS].
 unfold raise;rewrite ArithmeticWorkerEnvironmentState.state_rename.
 eapply ArithmeticWorkerEnvironmentState.introduce.
 - eapply and_left;apply here.
 - eapply transitive;[eapply and_left;eapply and_right;apply here|apply successor_monotone;relax PK].
 - eapply and_left;do 3 eapply and_right;apply here.
 - do 4 eapply and_right;apply here.
Defined.
End ArithmeticSourceDepthBounds.
Print Assumptions ArithmeticSourceDepthBounds.from_source.
Print Assumptions ArithmeticSourceDepthBounds.forget.

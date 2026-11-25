(** The beta rule now has only its three binary body constructors as
    remaining cases, with the literal source histories fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSourceBetaSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceLocalSweeps ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories ArithmeticBoundedDigits
 ArithmeticSourcePremiseInduction ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceLocalWindows ArithmeticVariableIndexObservation ArithmeticSourceBetaOuterVariable
 ArithmeticSourceBetaSelectedVariable ArithmeticSourceBetaSort ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame ArithmeticSourceBinderTrip ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticTypedHeadCases ArithmeticSourceBetaLeafCases ArithmeticBinaryConstructors.
Module ArithmeticSourceBetaHeadCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Definition nodes:=forall G e a b c r d i k w p wa wc wt wx v q j h u z shape left right,
 obs G e a b c r d i k w p wa wc wt wx v q j h u z->derives G (Eq (wt 7)(binary (tag shape) left right))->
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Theorem endpoints (close:nodes):ArithmeticSourceBetaSelection.endpoints_with true.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z B cap L F H C.
 pose (O:=ArithmeticSourceBetaLeafCases.Obs G e a b c r d i k w p wa wc wt wx v q j h u z B cap L F H C).
 destruct B as [tr o bg rr da dc dt dx];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 assert (M:derives G (conditions (at_model w))) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G (at_model w) (Succ (p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 eapply ArithmeticTypedHeadCases.cases;[exact M|eapply ArithmeticTypedSourceImages.typed;exact it| |].
 - intros J f variable a0 m eq;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
   pose proof (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as seen0.
   destruct variable;[exact (ArithmeticSourceBetaLeafCases.variable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 seen0 eq)|
   exact (ArithmeticSourceBetaLeafCases.universe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 seen0 eq)].
 - intros J f shape left right m eq;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
   pose proof (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as seen0.
   exact (close _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape left right seen0 eq).
Qed.
End ArithmeticSourceBetaHeadCases.
Print Assumptions ArithmeticSourceBetaHeadCases.endpoints.

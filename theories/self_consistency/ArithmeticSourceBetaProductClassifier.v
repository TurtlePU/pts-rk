(** A product-valued beta body fixes the classifier endpoint and its
    destination typing, even when the domain has positive grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSourceBetaSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceLocalSweeps ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories ArithmeticBoundedDigits
 ArithmeticSourcePremiseInduction ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceLocalWindows ArithmeticVariableIndexObservation ArithmeticSourceBetaOuterVariable
 ArithmeticSourceBetaSelectedVariable ArithmeticSourceBetaSort ArithmeticTypedSourceImages ArithmeticTypedSourceImageBinders ArithmeticTypedSourceBetaFrame ArithmeticSourceBinderTrip ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticBetaProductTyping ArithmeticSourceBetaLeafCases ArithmeticTypedSourceProductTyping ArithmeticSelectedCodomainLeaves ArithmeticFactTransport
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticSourceBinderPass ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedModelSyntax ArithmeticTypedSourceParallelContractum.
Module ArithmeticSourceBetaProductClassifier.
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
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation components:=ArithmeticTypedSourceProductTyping.components.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition sorted_at G e a b c r d i k w p wa wc wt wx v q j h u z sc (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wc 7)(srt sc))):derives G (And (Eq z (srt sc)) (sorted (at_model b)(p 2)(p 3) z (p 13))).
Proof.
 destruct O as [[tr o bg rr da dc dt dx] g L F H C];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid;pose proof (ArithmeticSourceBinderTrip.last tr) as last.
 pose (P:=at_model w);assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (p 2)(p 3)(p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ (p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dx ia) as ix.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr o bg) as win.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ (ArithmeticSourceBinderTrip.segment tr) paid last win L) as budget.
 eapply (ArithmeticSelectedCodomainLeaves.sort_value G P (at_model b)(ArithmeticTypedSourceParallelContractum.shared v q) v (p 2)(p 3)(wa 7)(wc 7)(wx 7)(p 13) sc h (p 12) z);
 [exact M|eapply and_left;do 2 eapply and_right;eapply and_left;exact last|exact (ArithmeticSourceBinderPass.in_last tr)|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|get budget| | |
 eapply ArithmeticTypedSourceImages.typed;exact ic|eapply ArithmeticTypedSourceImages.typed;exact ix|exact E|eapply and_right;exact C].
 all:eapply ArithmeticOrderDeductions.transitive;[apply (ArithmeticTermTowerBounds.height_monotone 256 1100);lia|eapply ArithmeticOrderDeductions.transitive;[do 2 eapply and_right;exact budget|first [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]]].
Qed.
Definition observe G e a b c r d i k w p wa wc wt wx v q j h u z A B X (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (E:derives G (Eq (wt 7)(Pi A B)))
 (use:forall J f sc sv,ext G J f->derives J (Eq (rn f (wc 7))(srt sc))->derives J (raw (at_model (moved f w)) Natural [sc;sv])->
 derives J (And (Eq (rn f z)(srt sc)) (sorted (at_model (moved f b))(rn f (p 2))(rn f (p 3))(rn f z)(rn f (p 13))))->
 derives J (rename_formula f X)):derives G X.
Proof.
 pose proof O as saved;destruct saved as [[tr o bg rr da dc dt dx] g L F H C];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid.
 pose (P:=at_model w);assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ (p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as it.
 assert (TY:derives G (typing P (Succ (p 2))(extend (p 3)(wa 7))(Pi A B)(wc 7))) by
 (eapply ArithmeticFactTransport.transport;[|eapply ArithmeticTypedSourceImages.typed;exact it];repeat first [split|exact E|apply eq_reflexivity|exact tt]).
 eapply ArithmeticBetaProductTyping.sort;[exact M|exact TY|];intros J f sc sv m eq nv.
 pose proof (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as child.
 eapply (use _ _ sc sv m eq nv);exact (sorted_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sc child eq).
Qed.
End ArithmeticSourceBetaProductClassifier.
Print Assumptions ArithmeticSourceBetaProductClassifier.observe.

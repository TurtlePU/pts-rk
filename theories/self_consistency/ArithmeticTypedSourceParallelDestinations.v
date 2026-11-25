(** Original application and beta source reserves bound every selected body
    or codomain history digit directly by the actual destination model seed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses
 ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelDigits ArithmeticTypedSourceParallelReadbackBudgets ArithmeticNormalHistorySyntax ArithmeticTowerRowSyntax ArithmeticTowerSyntax
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticReadbackNodeCases ArithmeticHereditaryNormalSyntax ArithmeticScopeConstructors ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticWorkerBodyParallelRoot
 ArithmeticSourceBinderLayout ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceBetaDispatch ArithmeticSourceBetaChildren
 ArithmeticSourceBetaWindow ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticTypedSourceImages.
Module ArithmeticTypedSourceParallelDestinations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation field:=ArithmeticTypedSourceParallelEntries.field.
Local Abbreviation annotation:=ArithmeticTypedSourceParallelEntries.annotation.
Local Abbreviation subject:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation fs:=(nat->term).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition chosen (s:bool) (t C:term):=if s then C else t.
Definition root_scope G P M p n a t x (Y:derives G (ready M p)) (M0:derives G (conditions P))
 (S:derives G (Le (syntax_bound P) M)) (BM:derives G (Le (normal_bound P) M))
 (B:derives G (Le (Add n (root a t x)) M)) (NA:derives G (normal P n a)) (NT:derives G (normal P (Succ n) t)) (NX:derives G (normal P n x)):
 derives G (scope M p n (root a t x)).
Proof.
 assert (ROOT:derives G (Le (root a t x) (region M))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact B|apply source_region]]).
 assert (NL:derives G (Le n (region M))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact B|apply source_region]]).
 eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[get Y| | |apply scope_room;assumption].
 - eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode);[get Y| | |apply scope_room;[exact NL|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact ROOT]]].
   + eapply ArithmeticTypedSourceParallelEntries.scope_charge;[exact M0|exact Y|exact S|eapply transitive;[exact (field G P n a 0 NA)|exact BM]|eapply transitive;[exact (field G P n a 1 NA)|exact BM]|exact NA].
   + eapply ArithmeticTypedSourceParallelEntries.scope_charge;[exact M0|exact Y|exact S|eapply transitive;[exact (field G P (Succ n) t 0 NT)|exact BM]|eapply transitive;[exact (field G P (Succ n) t 1 NT)|exact BM]|exact NT].
 - eapply ArithmeticTypedSourceParallelEntries.scope_charge;[exact M0|exact Y|exact S|eapply transitive;[exact (field G P n a 0 NA)|exact BM]|eapply transitive;[exact (field G P n x 1 NX)|exact BM]|exact NX].
Defined.
Definition stored G (e:fs) mid stop p q n a t x y l L k i z
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (WIN:derives G (ArithmeticTypedSourceParallelFunding.window e mid stop 384 l))
 (NA:derives G (normal (at_model mid) n a)) (NT:derives G (normal (at_model mid) (Succ n) t)) (NX:derives G (normal (at_model mid) n x))
 (Y:derives G (ready (e 4) p)) (N:derives G (frame q))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n (root a t x) y l L)) (I:derives G (Eq (Add k i) l))
 (Z:derives G (digitF L (Succ (q 0)) k z)):derives G (And (Le (Add n z) (digit stop)) (scope (e 4) p n z)).
Proof.
 pose (w:=iterate 384 (digit mid));pose (j:=ArithmeticTowerFixedIteration.advance 384 (index mid)).
 assert (IL:derives G (Le i l)) by (eapply right_equality;[exact I|apply ArithmeticDigitBounds.extend_left]).
 assert (end0:derives G (Le (last j i) (index stop))).
 { eapply transitive;[|eapply and_left;exact WIN];apply ArithmeticAdditionOrder.monotone;[apply ArithmeticSourceBinderLayout.ordered|apply ArithmeticProductComparison.monotone;[apply reflexive|exact IL]]. }
 pose proof (and_right _ _ _ (and_right _ _ _ WIN)) as DIG.
 pose proof (and_left _ _ _ (and_left _ _ _ O)) as End.
 assert (J:derives G (Le j (e 3))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact end0|exact End]]).
 pose proof (ArithmeticSourceStageConstruction.upper G e j w SG J DIG) as W.
 pose (P:=at_model mid).
 pose proof (ArithmeticSourceModelWitnesses.carriers G (seed mid) (digit mid) (and_right _ _ _ (and_right _ _ _ F))) as BB.
 assert (PRE:derives G (Le (iterate 256 (digit mid)) (e 4))) by (eapply transitive;[apply (height_monotone 256 384);lia|exact W]).
 pose proof (and_right _ _ _ BB) as CAR.
 assert (ROOT:derives G (Le (Add n (root a t x)) w)).
 { eapply (ArithmeticTypedSourceParallelEntries.root_price G n a t x (iterate 256 (digit mid))).
   all:eapply transitive;[first [exact (field G P n a 0 NA)|exact (field G P n a 1 NA)|exact (field G P (Succ n) t 1 NT)|exact (field G P n x 1 NX)]|exact CAR]. }
 eapply (ArithmeticTypedSourceParallelReadbackBudgets.later G p q (e 3) (e 4) (e 5) (e 6) n (root a t x) y l L j w k i z (index stop) (digit stop));
 [exact Y|exact N|exact SG|exact end0|exact End|exact H|exact DIG|exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ O)))|exact ROOT| |exact I|exact Z].
 eapply (root_scope _ P);[exact Y|get (and_left _ _ _ (and_left _ _ _ F))|eapply transitive;[eapply and_left;exact BB|exact PRE]|eapply transitive;[exact CAR|exact PRE]|eapply transitive;[exact ROOT|exact W]|exact NA|exact NT|exact NX].
Defined.
Theorem application G b (e:fs) mid stop r d z C (p w u q:fs) mode choice y L k i v
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (P:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data (at_model mid) p mode w))
 (GR:derives G (ArithmeticTypedSourceGradeCertificate.grade (at_model mid) (p 0) (p 1) (ArithmeticTypedSourceBinderPackets.pi (p 6) (p 7)) d))
 (Y:derives G (ready (e 4) u)) (N:derives G (frame q))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) (p 0) (root (annotation mode w) (chosen choice (subject mode w) (w 11)) (w 2)) y (Succ (w 15)) L))
 (I:derives G (Eq (Add k i) (Succ (w 15)))) (Z:derives G (digitF L (Succ (q 0)) k v)):
 derives G (And (Le (Add (p 0) v) (digit stop)) (scope (e 4) u (p 0) v)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))) as M.
 pose proof (ArithmeticTypedSourceParallelEntries.selected _ _ _ _ mode M D) as Ch.
 eapply (stored G e mid stop u q (p 0) (annotation mode w) (chosen choice (subject mode w) (w 11)) (w 2) y (Succ (w 15)) L k i v);[exact SG|exact F|exact O|eapply ArithmeticTypedSourceParallelFunding.application_data;[lia|exact E|exact SG|exact F|exact O|exact P|exact M|exact D|exact GR]|get Ch|destruct choice;get Ch|get Ch|exact Y|exact N|exact H|exact I|exact Z].
Qed.
Theorem beta G (e:fs) a b c r d u v w (p wa wc wt wx g q:fs) choice y L k i z (T:ArithmeticSourceBinderTrip.trip G e a b d u v w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (B:derives G (ArithmeticSourceBinderDomain.basis false e a d p))
 (HA:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (ArithmeticSourceBetaChildren.params p) wa))
 (HC:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (ArithmeticSourceBetaChildren.params p) wa wc))
 (HT:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (ArithmeticSourceBetaChildren.params p) wa wt))
 (HX:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (ArithmeticSourceBetaChildren.params p) wx))
 (Y:derives G (ready (e 4) g)) (N:derives G (frame q))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) (p 2) (root (wa 7) (chosen choice (wt 7) (wc 7)) (wx 7)) y (Succ (p 12)) L))
 (I:derives G (Eq (Add k i) (Succ (p 12)))) (Z:derives G (digitF L (Succ (q 0)) k z)):
 derives G (And (Le (Add (p 2) z) (digit b)) (scope (e 4) g (p 2) z)).
Proof.
 eapply (stored G e w b g q (p 2) (wa 7) (chosen choice (wt 7) (wc 7)) (wx 7) y (Succ (p 12)) L k i z);[exact (ArithmeticSourceBinderTrip.segment T)|exact (ArithmeticSourceBinderTrip.body_paid T)|exact (ArithmeticSourceBinderTrip.last T)|eapply ArithmeticTypedSourceParallelFunding.beta;[lia|exact T|exact O|exact B]|
 |destruct choice| |exact Y|exact N|exact H|exact I|exact Z].
 all:eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;first [exact HA|exact HT|exact HC|exact HX].
Qed.
End ArithmeticTypedSourceParallelDestinations.
Print Assumptions ArithmeticTypedSourceParallelDestinations.application.
Print Assumptions ArithmeticTypedSourceParallelDestinations.beta.

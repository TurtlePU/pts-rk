(** The original graded source reserve pays for the recovered clock and
    substitution in its destination model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceLocations
 ArithmeticSourceStageConstruction ArithmeticSourceWindowBudget ArithmeticSourceBinderLayout ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps
 ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperStripBudget ArithmeticTypedSourceSuperReplayHeight
 ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticGreedyDestinationReceipt ArithmeticGreedyResidualEndpoint ArithmeticParallelPassBounds
 ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticAdditionCancellation ArithmeticTypedModelSyntax ArithmeticBoundedDigits.
Module ArithmeticTypedSourceReadbackWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation receipt:=ArithmeticGreedyDestinationReceipt.receipt.
Local Opaque iterate.
Definition room G e mid stop r (W:derives G (win e mid stop 1178 (Succ r))):derives G (Le (adv 1100 (final mid r)) (index stop)).
Proof. apply (ArithmeticTypedSourceSuperStripBudget.margin 1100 1100 ltac:(lia) G (adv 384 (index mid)) (Succ r) (Succ r));[apply reflexive|eapply and_left;exact W]. Defined.
Definition costs G e mid stop r v (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (W:derives G (win e mid stop 1178 (Succ r))) (D:derives G (digitF (e 6) (e 5) (final mid r) v)):
 derives G (And (Le (syntax_bound (at_model mid)) v) (And (Le (normal_bound (at_model mid)) v) (Le (iterate 1100 v) (seed stop)))).
Proof.
 pose proof (room _ _ _ _ _ W) as T.
 assert (J:derives G (Le (index stop) (e 3))) by (eapply and_left;eapply and_left;exact O).
 assert (K:derives G (Le (final mid r) (e 3))) by (eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 1100)|eapply transitive;[exact T|exact J]]).
 pose proof (ArithmeticSourceModelWitnesses.carriers G (seed mid) (digit mid) (and_right _ _ _ (and_right _ _ _ F))) as P.
 assert (B:derives G (Le (iterate 256 (digit mid)) v)).
 { eapply (ArithmeticSourceWindowBudget.repeated 256 G (e 3) (e 4) (e 5) (e 6) (index mid) (final mid r));[exact SG| |exact K| |exact D].
   - eapply transitive;[apply (ArithmeticSourceBinderLayout.increase G 256 384);lia|apply ArithmeticAdditionCancellation.extend_right].
   - eapply and_left;eapply and_right;do 2 eapply and_left;exact F. }
 apply and_intro;[eapply transitive;[eapply and_left;exact P|exact B]|apply and_intro;[eapply transitive;[eapply and_right;exact P|exact B]|]].
 eapply transitive;[eapply (ArithmeticSourceWindowBudget.repeated 1100 G (e 3) (e 4) (e 5) (e 6) (final mid r) (index stop));[exact SG|exact T|exact J|exact D|eapply and_left;eapply and_right;eapply and_left;exact O]|eapply and_right;exact O].
Defined.
Definition accept G P N Z v p n t x u r L (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MZ:derives G (conditions Z))
 (M:derives G (ready v p)) (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (BS:derives G (Le (iterate 1100 v) (syntax_bound Z))) (BN:derives G (Le (iterate 1100 v) (normal_bound Z)))
 (T:derives G (nf P (Succ n) t)) (X:derives G (nf P n x)) (U:derives G (nf N n u)) (H:derives G (next (share v p) n t x L r u)):
 derives G (receipt Z n t x u).
Proof.
 pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ M) as F.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ H) as E.
 assert (B:derives G (Le n v)) by (eapply transitive;[exact (ArithmeticTypedSourceParallelEntries.field G P n x 0 X)|exact N0]).
 pose proof (ArithmeticGreedyLocalPrice.total G v p P n u r S0 N0 B E) as C.
 eapply (ArithmeticGreedyDestinationReceipt.accept G Z (share v p) (ArithmeticGreedyBoundedEndpoint.price P (share v p) n u r));[exact MZ|exact F| | | |].
 - eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|eapply transitive;[apply (height_monotone 232 1100);lia|exact BS]].
 - eapply transitive;[eapply and_left;exact C|exact BS].
 - eapply transitive;[eapply and_right;exact C|exact BN].
 - exact (ArithmeticGreedyBoundedEndpoint.read G P (share v p) N n t x u r L MP F MN T X U H).
Defined.
Theorem staged G e mid stop v p N n t x u r L (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid))
 (O:derives G (ends e stop)) (W:derives G (win e mid stop 1178 (Succ r))) (D:derives G (digitF (e 6) (e 5) (final mid r) v))
 (M:derives G (ready v p)) (MN:derives G (conditions N)) (T:derives G (nf (at_model mid) (Succ n) t)) (X:derives G (nf (at_model mid) n x))
 (U:derives G (nf N n u)) (H:derives G (next (share v p) n t x L r u)):derives G (receipt (at_model stop) n t x u).
Proof.
 pose proof (costs _ _ _ _ _ _ SG F O W D) as K.
 eapply (accept G (at_model mid) N (at_model stop) v p n t x u r L);[eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact F|exact MN|
 eapply and_left;do 2 eapply and_right;eapply and_left;exact O|exact M|eapply and_left;exact K|eapply and_left;eapply and_right;exact K| | |exact T|exact X|exact U|exact H].
 - eapply transitive;[do 2 eapply and_right;exact K|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[do 2 eapply and_right;exact K|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
End ArithmeticTypedSourceReadbackWindow.
Print Assumptions ArithmeticTypedSourceReadbackWindow.staged.

(** Choose the two actual greedy histories in the workspace of their final
    tower row. The remaining rows of the source window can then pay for
    readback of those histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticDomainSyntax ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticTowerPrefixDigits ArithmeticTowerLocalPrefix ArithmeticTermTowerBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticSourceWindowBudget ArithmeticWorkerBodyParallelRoot ArithmeticParallelRoundResources
 ArithmeticTowerFixedIteration ArithmeticFusedZeroFrameWitnesses ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceParallelEntries
 ArithmeticTypedSourceParallelResiduals ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationReserve
 ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceBinderPackets ArithmeticSourceBetaChildren ArithmeticTypedSourceBetaDispatch ArithmeticTypedSourceImages
 ArithmeticSourceBinderLayout ArithmeticSourceBinderTrip ArithmeticSourceBetaWindow ArithmeticSourceBinderDomain ArithmeticDigitSubstitution.
Module ArithmeticTypedSourceLocalSweeps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation advance:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation parts:=ArithmeticTypedSourceParallelEntries.parts.
Local Abbreviation cert:=ArithmeticTypedSourceParallelEntries.certificate.
Local Abbreviation residuals:=ArithmeticTypedSourceParallelResiduals.certificate.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition choose G h M b T n j w r k v P a t C x (F:derives G (segment h M b T)) (L:derives G (Le (last j r) k))
 (K:derives G (Le k h)) (D:derives G (digitF T b j w)) (E:derives G (digitF T b k v))
 (MP:derives G (conditions P)) (S0:derives G (Le (syntax_bound P) w)) (N0:derives G (Le (normal_bound P) w))
 (B1:derives G (Le (Add n (root a t x)) w)) (B2:derives G (Le (Add n (root a C x)) w))
 (N:derives G (parts P n a t C x)):derives G (cert Zero v Zero Zero n a t C x r).
Proof.
 assert (J:derives G (Le j k)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]).
 pose proof (ArithmeticSourceWindowBudget.repeated 0 G h M b T j k w v F J K D E) as W.
 eapply (ArithmeticTowerLocalPrefix.with_prefix G h M b T k v);[exact F|exact K|exact E|].
 intros A f m U SG R;rewrite ArithmeticTypedSourceParallelEntries.certificate_rename.
 eapply (ArithmeticTypedSourceParallelEntries.choose A (rename_term f k) (rename_term f v) (Succ (rename_term f v)) U (rename_term f n) (rename_term f j) (rename_term f w) (rename_term f r) (rename_parameters f P)).
 - exact SG. - exact (m _ L). - eapply ArithmeticTowerPrefixDigits.retrieve;[exact R|exact (m _ J)|carry m D ArithmeticBoundedDigitSubstitution.bounded_digit_rename].
 - carry m MP conditions_rename. - eapply transitive;[exact (m _ S0)|exact (m _ W)]. - eapply transitive;[exact (m _ N0)|exact (m _ W)].
 - pose proof (m _ B1) as z;cbn [rename_formula rename_term] in z;rewrite ArithmeticWorkerBodyParallelRoot.root_rename in z;exact z.
 - pose proof (m _ B2) as z;cbn [rename_formula rename_term] in z;rewrite ArithmeticWorkerBodyParallelRoot.root_rename in z;exact z.
 - carry m N ArithmeticTypedSourceParallelEntries.parts_rename.
Defined.
Definition final mid r:=last (advance 384 (index mid)) (Succ r).
Definition at_row G (e:nat->term) mid stop n a t C x r v (SG:derives G (supplied e))
 (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (WIN:derives G (ArithmeticTypedSourceParallelFunding.window e mid stop 384 (Succ r)))
 (D:derives G (digitF (e 6) (e 5) (final mid r) v)) (N:derives G (parts (at_model mid) n a t C x)):
 derives G (residuals v n a t C x r).
Proof.
 pose (j:=advance 384 (index mid));pose (w:=iterate 384 (digit mid));pose (P:=at_model mid).
 pose proof (and_right _ _ _ WIN) as W.
 assert (K:derives G (Le (final mid r) (e 3))) by
 (eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticSourceBinderLayout.ordered|eapply and_left;exact W]).
 pose proof (ArithmeticSourceModelWitnesses.carriers G (seed mid) (digit mid) (and_right _ _ _ (and_right _ _ _ F))) as CAR.
 pose proof (and_right _ _ _ CAR) as NR.
 assert (MP:derives G (conditions P)) by exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))).
 assert (na:derives G (ArithmeticHereditaryNormalSyntax.normal P n a)) by (get N).
 assert (nt:derives G (ArithmeticHereditaryNormalSyntax.normal P (Succ n) t)) by (get N).
 assert (nc:derives G (ArithmeticHereditaryNormalSyntax.normal P (Succ n) C)) by (get N).
 assert (nx:derives G (ArithmeticHereditaryNormalSyntax.normal P n x)) by (get N).
 eapply (ArithmeticTypedSourceParallelResiduals.refine G P Zero v Zero Zero);[exact MP|exact N|].
 eapply (choose G (e 3) (e 4) (e 5) (e 6) n j w (Succ r) (final mid r) v P);[exact SG|apply reflexive|exact K|eapply and_right;exact W|exact D|exact MP| | | | |exact N].
 all:try solve [eapply transitive;[first [exact (and_left _ _ _ CAR)|exact NR]|apply (height_monotone 256 384);lia]].
 all:eapply (ArithmeticTypedSourceParallelEntries.root_price G n _ _ _ (iterate 256 (digit mid))).
 all:eapply transitive;[first [exact (ArithmeticTypedSourceParallelEntries.field G P n a 0 na)|exact (ArithmeticTypedSourceParallelEntries.field G P n a 1 na)|
 exact (ArithmeticTypedSourceParallelEntries.field G P (Succ n) t 1 nt)|exact (ArithmeticTypedSourceParallelEntries.field G P (Succ n) C 1 nc)|
 exact (ArithmeticTypedSourceParallelEntries.field G P n x 1 nx)]|exact NR].
Defined.
End ArithmeticTypedSourceLocalSweeps.
Print Assumptions ArithmeticTypedSourceLocalSweeps.choose.
Print Assumptions ArithmeticTypedSourceLocalSweeps.at_row.

(** The two selected histories of a genuine graded source rule carry their
    destination readback continuations. The witnesses, including the
    local workspace digit, remain bounded existential quantifiers of EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceReadbackReceipts
 ArithmeticTypedSourceLocalSweeps ArithmeticTypedSourceLocalWindows ArithmeticTypedSourceParallelEntries ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks
 ArithmeticTowerRowSyntax ArithmeticBoundedDigits ArithmeticTypedModelSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticHereditaryNormalSetup
 ArithmeticSourceBinderLayout ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticSourceBetaWindow ArithmeticTypedSourceBetaDispatch ArithmeticSourceBetaChildren
 ArithmeticTypedSourceImages ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceGradeCertificate
 ArithmeticTypedSourceBinderPackets ArithmeticSourcePremiseInduction ArithmeticDigitSubstitution.
Module ArithmeticTypedSourceReadbackSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation pair:=ArithmeticTypedSourceReadbackReceipts.pair.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation parts:=ArithmeticTypedSourceParallelEntries.parts.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition selection (e:nat->term) mid stop N n a t C x r:=BEx (e 4)
 (And (digitF (shift_term(e 6)) (shift_term(e 5)) (shift_term(final mid r)) (Var 0))
 (pair (Var 0) (rename_parameters S N) (at_model (moved S stop)) (shift_term n) (shift_term a) (shift_term t) (shift_term C) (shift_term x) (shift_term r))).
Theorem staged G e mid stop N n a t C x r (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (W:derives G (win e mid stop 384 (Succ r))) (E:derives G (win e mid stop 1178 (Succ r))) (MN:derives G (conditions N))
 (P:derives G (parts (at_model mid) n a t C x)):derives G (selection e mid stop N n a t C x r).
Proof.
 pose proof (ArithmeticTypedSourceReadbackWindow.room _ _ _ _ _ E) as R.
 assert (I:derives G (Le (final mid r) (e 3))) by (eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 1100)|eapply transitive;[exact R|do 2 eapply and_left;exact O]]).
 pose proof (ArithmeticTowerRowSyntax.node_digits _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ SG I)) as H.
 unfold selection;refine (ArithmeticBoundedBlockMapping.map_block 1 (e 4) G _ _ _ H);apply and_intro;[apply here|].
 match goal with |-derives (?A::?K) _=>assert (m:mv G (A::K) S) by (intros Z Y;do 2 apply under;apply renaming;exact Y);pose proof (here K A) as D end.
 unfold shift_term in D;rewrite ArithmeticTypedSourceLocalWindows.final_ren in D.
 pose proof (m _ SG) as sg;rewrite supplied_rename in sg;pose proof (m _ F) as f;rewrite ArithmeticSourceStageConstruction.funded_rename in f.
 pose proof (m _ O) as o;rewrite ends_rename in o;pose proof (m _ E) as e0;rewrite ArithmeticTypedSourceLocalWindows.window_ren in e0.
 pose proof (m _ P) as p;rewrite ArithmeticTypedSourceParallelEntries.parts_rename,at_model_rename in p.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ (act S e) (moved S mid) (moved S stop) (shift_term r) (Var 0) sg f o e0 D) as k.
 apply (ArithmeticTypedSourceReadbackReceipts.refine _ (at_model (moved S mid)));[|exact p|].
 - unfold ArithmeticTypedSourceReadbackReceipts.priced;apply and_intro;[eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact f|apply and_intro;[carry m MN conditions_rename|]].
   apply and_intro;[eapply and_left;do 2 eapply and_right;eapply and_left;exact o|apply and_intro;[eapply and_left;exact k|]].
   apply and_intro;[eapply and_left;eapply and_right;exact k|apply and_intro].
   + eapply transitive;[do 2 eapply and_right;exact k|apply ArithmeticTypedModelSyntax.syntax_cover].
   + eapply transitive;[do 2 eapply and_right;exact k|apply ArithmeticTypedModelSyntax.normal_cover].
 - eapply (ArithmeticTypedSourceLocalSweeps.at_row _ (act S e) (moved S mid) (moved S stop));[exact sg|exact f|carry m W ArithmeticTypedSourceLocalWindows.window_ren|exact D|exact p].
Qed.
Theorem application G b e mid stop N r d z C (p w:nat->term) mode
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data (at_model mid) p mode w))
 (H:derives G (ArithmeticTypedSourceGradeCertificate.grade (at_model mid) (p 0) (p 1) (ArithmeticTypedSourceBinderPackets.pi (p 6) (p 7)) d))
 (MN:derives G (conditions N)):
 derives G (selection e mid stop N (p 0) (ArithmeticTypedSourceParallelEntries.annotation mode w) (ArithmeticTypedSourceParallelEntries.subject mode w) (w 11) (w 2) (w 15)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))) as M.
 eapply staged;[exact SG|exact F|exact O| | |exact MN|eapply ArithmeticTypedSourceParallelEntries.selected;[exact M|exact D]].
 all:eapply ArithmeticTypedSourceParallelFunding.application_data;[lia|exact E|exact SG|exact F|exact O|exact L|exact M|exact D|exact H].
Qed.
Theorem beta G e a b c N r d u v w (p wa wc wt wx:nat->term) (T:ArithmeticSourceBinderTrip.trip G e a b d u v w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (B:derives G (ArithmeticSourceBinderDomain.basis false e a d p))
 (HA:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (ArithmeticSourceBetaChildren.params p) wa))
 (HC:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (ArithmeticSourceBetaChildren.params p) wa wc))
 (HT:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (ArithmeticSourceBetaChildren.params p) wa wt))
 (HX:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (ArithmeticSourceBetaChildren.params p) wx)) (MN:derives G (conditions N)):
 derives G (selection e w b N (p 2) (wa 7) (wt 7) (wc 7) (wx 7) (p 12)).
Proof.
 eapply staged;[exact (ArithmeticSourceBinderTrip.segment T)|exact (ArithmeticSourceBinderTrip.body_paid T)|exact (ArithmeticSourceBinderTrip.last T)| | |exact MN|].
 1,2:eapply ArithmeticTypedSourceParallelFunding.beta;[lia|exact T|exact O|exact B].
 unfold parts;apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;first [exact HA|exact HT|exact HC|exact HX].
Qed.
End ArithmeticTypedSourceReadbackSelection.
Print Assumptions ArithmeticTypedSourceReadbackSelection.application.
Print Assumptions ArithmeticTypedSourceReadbackSelection.beta.

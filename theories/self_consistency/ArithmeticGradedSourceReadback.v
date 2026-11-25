(** At domain grade zero the selected history yields an unconditional
    readback of the original raw substitution in its designated table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticHereditaryNormalSetup
 ArithmeticGradedSourceRemainder ArithmeticSourceSubstitutionDestination ArithmeticSourceSubstitutionRawReadback ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticSourceLocations ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceApplicationReadback
 ArithmeticTypedSourceReadbackReceipts ArithmeticTypedSourceLocalSweeps ArithmeticTypedModelSyntax ArithmeticSourceStageConstruction ArithmeticTypedSourceParallelFunding ArithmeticTermTowerBounds ArithmeticBoundedDigits.
Module ArithmeticGradedSourceReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation graded:=ArithmeticGradedSourceRemainder.graded.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation raw:=ArithmeticSourceSubstitutionRawReadback.raw.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition forget G P q n t x L r u g (H:derives G (graded P q n t x L r u g)):derives G (next q n t x L r u).
Proof. refine (ArithmeticBoundedBlockMapping.map_block 1 (q 0) G _ _ _ H);eapply and_left;apply here. Qed.
Theorem receive G P a v p Z u r L g (D:derives G (raw P a)) (W:derives G (Le (a 0) v)) (M:derives G (ready v p))
 (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v)) (MZ:derives G (conditions Z))
 (BS:derives G (Le (it 1100 v) (syntax_bound Z))) (BN:derives G (Le (it 1100 v) (normal_bound Z)))
 (E:derives G (Eq r Zero)) (H:derives G (graded P (share v p) (a 4)(a 8)(a 6) L r u g)):
 derives G (readable Z (a 4)(a 9) u).
Proof.
 pose proof (forget _ _ _ _ _ _ _ _ _ _ H) as HN.
 eapply ArithmeticGradedSourceRemainder.terminal;[exact E|exact H|];intros J f N m md nf;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename.
 eapply (ArithmeticSourceSubstitutionDestination.accept J (rename_parameters f P) (ren f a) (rn f v) (ren f p) (rename_parameters f Z) N (rn f u) (rn f r) (rn f L));
 [carry m D ArithmeticSourceSubstitutionRawReadback.raw_ren|exact (m _ W)|carry m M ArithmeticParallelPassBounds.ready_rename|exact (m _ S0)|exact (m _ N0)|
 carry m MZ conditions_rename| | |exact md|exact nf|].
 - pose proof (m _ BS) as b;cbn [rename_formula] in b;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - pose proof (m _ BN) as b;cbn [rename_formula] in b;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - pose proof (m _ HN) as h;rewrite ArithmeticTypedSourceParallelContractum.next_rename,ArithmeticTypedSourceReadbackReceipts.next_move in h;exact h.
Qed.
Theorem staged G e mid stop a v p u r L g (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid))
 (O:derives G (ends e stop)) (W:derives G (ArithmeticTypedSourceParallelFunding.window e mid stop 1178 (Succ r)))
 (V:derives G (ArithmeticBoundedDigits.digitF (e 6) (e 5) (ArithmeticTypedSourceLocalSweeps.final mid r) v))
 (D:derives G (raw (at_model mid) a)) (R:derives G (Le (a 0) (e 0))) (M:derives G (ready v p)) (E:derives G (Eq r Zero))
 (H:derives G (graded (at_model mid) (share v p) (a 4)(a 8)(a 6) L r u g)):derives G (readable (at_model stop) (a 4)(a 9) u).
Proof.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ SG F O W V) as K.
 eapply receive;[exact D| |exact M|get K|get K|eapply and_left;do 2 eapply and_right;eapply and_left;exact O| | |exact E|exact H].
 - eapply transitive;[exact R|];eapply transitive;[eapply and_left;eapply and_right;exact F|].
   eapply transitive;[eapply and_right;eapply and_left;exact F|];eapply transitive;[apply ArithmeticTypedModelSyntax.syntax_cover|eapply and_left;exact K].
 - eapply transitive;[do 2 eapply and_right;exact K|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[do 2 eapply and_right;exact K|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
End ArithmeticGradedSourceReadback.
Print Assumptions ArithmeticGradedSourceReadback.staged.

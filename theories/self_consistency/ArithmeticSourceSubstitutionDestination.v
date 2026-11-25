(** A normal endpoint of the residual history supplies an actual clock in
    the source rule's designated destination, starting at its raw result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticTermTowerBounds
 ArithmeticSourceSubstitutionRawReadback ArithmeticSourceSubstitutionReadbackPrice ArithmeticGreedyBoundedEndpoint ArithmeticConstructedStandardReadbackSyntax
 ArithmeticReadbackWitness ArithmeticTypedSourceApplicationReadback ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceReadbackWindow ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds
 ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps ArithmeticTypedModelSyntax ArithmeticBoundedDigits.
Module ArithmeticSourceSubstitutionDestination.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation raw:=ArithmeticSourceSubstitutionRawReadback.raw.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition transfer G P B n s u (M:derives G (conditions P)) (S:derives G (Le (sx B) (syntax_bound P))) (N:derives G (Le (nx B) (normal_bound P)))
 (D:derives G (package B n s u)):derives G (readable P n s u).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 _);[|exact D];unfold raise;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 3 (ArithmeticConstructedStandardReadbackSyntax.storage B) G A) as m;pose proof (here K A) as h end.
 set (f:=fun i=>3+i);pose (Z:=rename_parameters f P);pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 eapply (ArithmeticTypedSourceApplicationReadback.transport _ Z (sx (up 3 B)) (nx (up 3 B)) (Var 2) (Var 1));[|eapply and_left;exact h|eapply and_left;eapply and_right;exact h|].
 - apply and_intro;[apply and_intro;[exact (original_model _ _ mm)|exact (normal_model _ _ mm)]|apply and_intro].
   + pose proof (m _ S) as k;cbn [rename_formula] in k;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in k;exact k.
   + pose proof (m _ N) as k;cbn [rename_formula] in k;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in k;exact k.
 - eapply (ArithmeticReadbackWitness.introduce _ _ _ _ _ _ (Var 0));do 2 eapply and_right;exact h.
Defined.
Theorem accept G P a v p Z N u r L (D:derives G (raw P a)) (W:derives G (Le (a 0) v))
 (M:derives G (ready v p)) (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (MZ:derives G (conditions Z)) (BS:derives G (Le (iterate 1100 v) (syntax_bound Z))) (BN:derives G (Le (iterate 1100 v) (normal_bound Z)))
 (MN:derives G (conditions N)) (U:derives G (ArithmeticHereditaryNormalSyntax.normal N (a 4) u)) (H:derives G (next (share v p) (a 4) (a 8) (a 6) L r u)):
 derives G (readable Z (a 4) (a 9) u).
Proof.
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ H) as E.
 pose proof (ArithmeticSourceSubstitutionReadbackPrice.total G v p P a u r S0 N0 W D E) as cost.
 eapply transfer;[exact MZ|eapply transitive;[eapply and_left;exact cost|exact BS]|eapply transitive;[eapply and_right;exact cost|exact BN]|].
 exact (ArithmeticSourceSubstitutionRawReadback.original _ _ _ _ _ _ _ _ D (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ M) MN U H).
Qed.
Theorem staged G e mid stop a v p N u r L (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid))
 (O:derives G (ends e stop)) (W:derives G (win e mid stop 1178 (Succ r))) (V:derives G (digitF (e 6) (e 5) (final mid r) v))
 (D:derives G (raw (at_model mid) a)) (R:derives G (Le (a 0) (e 0))) (M:derives G (ready v p))
 (MN:derives G (conditions N)) (U:derives G (ArithmeticHereditaryNormalSyntax.normal N (a 4) u)) (H:derives G (next (share v p) (a 4)(a 8)(a 6) L r u)):
 derives G (readable (at_model stop) (a 4)(a 9) u).
Proof.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ SG F O W V) as K.
 eapply (accept G (at_model mid) a v p (at_model stop) N u r L);[exact D| |exact M|get K|get K|eapply and_left;do 2 eapply and_right;eapply and_left;exact O| | |exact MN|exact U|exact H].
 - eapply transitive;[exact R|];eapply transitive;[eapply and_left;eapply and_right;exact F|].
   eapply transitive;[eapply and_right;eapply and_left;exact F|];eapply transitive;[apply ArithmeticTypedModelSyntax.syntax_cover|eapply and_left;exact K].
 - eapply transitive;[do 2 eapply and_right;exact K|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[do 2 eapply and_right;exact K|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
End ArithmeticSourceSubstitutionDestination.
Print Assumptions ArithmeticSourceSubstitutionDestination.staged.

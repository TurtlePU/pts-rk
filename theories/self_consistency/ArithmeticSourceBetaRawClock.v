(** The two sides of the literal beta equality read to the same selected
    endpoint. Only the independently observed endpoint normality is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticTermTowerBounds
 ArithmeticSourceSubstitutionRawReadback ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceBetaClock ArithmeticGreedyBoundedEndpoint ArithmeticConstructedStandardReadbackSyntax
 ArithmeticBetaPrefix ArithmeticTypedSourceApplicationReadback ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSourceBetaRawClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation raw:=ArithmeticSourceSubstitutionRawReadback.raw.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation redex:=ArithmeticBetaPrefix.redex.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition both Z (a:nat->term) A u:=And (readable Z (a 4) (redex A (a 7)(a 5)) u) (readable Z (a 4) (a 9) u).
Lemma both_ren Z a A u f:rename_formula f (both Z a A u)=both (rename_parameters f Z)(ren f a)(rename_term f A)(rename_term f u).
Proof. unfold both;cbn [rename_formula];rewrite !ArithmeticTypedSourceApplicationReadback.readable_rename,ArithmeticBetaPrefix.redex_rename;reflexivity. Qed.
Definition from_package G P a Z A ca an u B L (D:derives G (raw P a)) (DA:derives G (read P (a 4) A ca an))
 (MZ:derives G (conditions Z)) (W:derives G (Le (a 0) L)) (P0:derives G (Le (syntax_bound P) L)) (P1:derives G (Le (normal_bound P) L))
 (X0:derives G (Le (sx B) L)) (X1:derives G (Le (nx B) L)) (S:derives G (Le (iterate 256 L) (syntax_bound Z))) (N:derives G (Le (iterate 256 L) (normal_bound Z)))
 (H:derives G (package B (a 4)(a 9) u)):derives G (both Z a A u).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 _);[|exact H];unfold raise;rewrite both_ren.
 match goal with |-derives (?X::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 3 (ArithmeticConstructedStandardReadbackSyntax.storage B) G X) as m;pose proof (here K X) as h end.
 set (f:=fun i=>3+i);pose (a':=ren f a);pose proof (m _ D) as d0;rewrite ArithmeticSourceSubstitutionRawReadback.raw_ren in d0.
 eapply (ArithmeticSourceBetaClock.from_clock _ (rename_parameters f P) (rename_parameters f Z) (a' 0)(a' 1)
 (sx (up 3 B))(nx (up 3 B))(Var 2)(Var 1)(a' 4)(up 3 A)(a' 7)(a' 5)(a' 9)(up 3 ca)(up 3 an)(a' 11)(a' 8)(a' 12)(a' 6)(Var 0)(up 3 u)(up 3 L)).
 - get d0. - carry m MZ conditions_rename. - get d0. - get h. - get h.
 - pose proof (m _ S) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
 - pose proof (m _ N) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
 - exact (m _ P0). - exact (m _ P1). - exact (m _ W).
 - pose proof (m _ X0) as z;cbn [rename_formula] in z;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in z;exact z.
 - pose proof (m _ X1) as z;cbn [rename_formula] in z;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in z;exact z.
 - carry m DA ArithmeticTypedSourcePackets.read_rename. - get d0. - get d0. - get d0. - get h.
Defined.
Local Opaque iterate.
Theorem original G P a Z A ca an v p N u r L (D:derives G (raw P a)) (DA:derives G (read P (a 4) A ca an)) (W:derives G (Le (a 0) v))
 (M:derives G (ready v p)) (P0:derives G (Le (syntax_bound P) v)) (P1:derives G (Le (normal_bound P) v))
 (MZ:derives G (conditions Z)) (S:derives G (Le (iterate 1356 v) (syntax_bound Z))) (B:derives G (Le (iterate 1356 v) (normal_bound Z)))
 (MN:derives G (conditions N)) (U:derives G (normal N (a 4) u)) (H:derives G (next (share v p) (a 4)(a 8)(a 6) L r u)):
 derives G (both Z a A u).
Proof.
 pose proof (ArithmeticSourceSubstitutionRawReadback.original G P a (share v p) N u r L D (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ M) MN U H) as h.
 pose proof (ArithmeticSourceSubstitutionReadbackPrice.total _ v p P a u r P0 P1 W D (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ H)) as c.
 rewrite (iterate_add 256 1100) in S,B.
 eapply (from_package _ _ _ _ _ _ _ _ _ (iterate 1100 v));[exact D|exact DA|exact MZ| | | |eapply and_left;exact c|eapply and_right;exact c|exact S|exact B|exact h].
 all:eapply transitive;[first [exact W|exact P0|exact P1]|apply increasing].
Qed.
End ArithmeticSourceBetaRawClock.
Print Assumptions ArithmeticSourceBetaRawClock.original.

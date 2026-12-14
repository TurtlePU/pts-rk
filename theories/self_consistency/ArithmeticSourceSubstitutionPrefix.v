(** Open the counted substitutions for the two original ReadN witnesses.
    Their actual clocks are bounded by the clocks in the input packet. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceSubstitutionPrefixPoint ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedZeroFrameWitnesses ArithmeticReadbackSubstitutionTransport ArithmeticConstructedSubstitutionSyntax ArithmeticReadbackCommonChain ArithmeticStandardChainSyntax.
Module ArithmeticSourceSubstitutionPrefix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceSubstitutionPrefixPoint.ArithmeticSourceSubstitutionPrefixPoint.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation pack:=ArithmeticConstructedSubstitutionSyntax.package.
Local Abbreviation inner:=ArithmeticReadbackSubstitutionTransport.inner.
Local Abbreviation run:=ArithmeticReadbackSubstitutionTransport.result.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation obs:=ArithmeticReadbackCommonChain.result.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition from_package G p i l (F:derives G (setup p)) (I:derives G (Le i (p 18))) (L:derives G (Le l (p 19)))
 (H:derives G (pack (p 0) (p 11) Zero (p 12) (p 13) l (p 14) i (p 15))):derives G (result p).
Proof.
 eapply (eliminate 9 _);[|exact H];unfold raise;rewrite result_ren.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 9 (ArithmeticConstructedSubstitutionSyntax.storage (p 0)) G A) as m end.
 eapply (from_point _ (ren (fun i=>9+i) p) (up 9 i) (up 9 l) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [carry m F setup_ren|exact (m _ I)|exact (m _ L)|apply here].
Defined.
Definition from_inner G p i (F:derives G (setup p)) (I:derives G (Le i (p 18)))
 (H:derives G (inner (p 0) (p 11) (p 14) (p 15) (p 12) (p 13) i (p 19))):derives G (result p).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?A::?K) _=>assert (m:move G (A::K) S) by (intros X d;apply under,renaming;exact d) end.
 eapply (from_package _ (ren S p) (shift_term i) (Var 0));[carry m F setup_ren|exact (m _ I)|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition connect G p N H S (F:derives G (setup p)) (M:derives G (common (p 0) (p 1) N H S))
 (B:derives G (obs (p 0) (p 1) N S (Succ(p 11)) (p 14) (p 18) (p 15)))
 (A:derives G (obs (p 0) (p 1) N S (p 11) (p 12) (p 19) (p 13))):derives G (result p).
Proof.
 pose proof (ArithmeticReadbackSubstitutionTransport.from_results _ _ _ _ _ _ _ _ _ _ _ _ _ M B A) as R.
 eapply ex_elim;[exact R|];unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?D::?K) _=>assert (m:move G (D::K) Datatypes.S) by (intros X d;apply under,renaming;exact d) end.
 eapply (from_inner _ (ren Datatypes.S p) (Var 0));[carry m F setup_ren|eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticSourceSubstitutionPrefix.
Print Assumptions ArithmeticSourceSubstitutionPrefix.connect.

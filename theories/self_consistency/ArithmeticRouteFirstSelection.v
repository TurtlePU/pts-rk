(** Recover the original binder and argument at a variable selection in a
    one-digit history. The equality of its before/after depths and original
    variable code is derived by inverting the zero-length prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteInversion ArithmeticOccurrenceRouteInduction ArithmeticSingletonActionWord ArithmeticVariableRouteSyntax ArithmeticVariableRouteBounds ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRouteFirstSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation var:=(unary TVar).
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Abbreviation track:=ArithmeticOccurrenceRoutes.track.
Local Abbreviation seed:=ArithmeticVariableRouteBounds.seed.
Local Abbreviation selected:=ArithmeticVariableRouteSyntax.selected.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition empty G p b w m t l n u a (M:derives G (ArithmeticOccurrenceRoutes.tables p))(P:derives G (track p b Zero w m t l n u a)):derives G (And (Eq w Zero)(And (Eq n m)(And (Eq u t)(Eq a l)))).
Proof.
 eapply (ArithmeticOccurrenceRouteInversion.invert G p b Zero w m t l n u a);[exact M|exact P|];intros J g mv k s E O;destruct k;[|apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|exact (E 1)]|apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|exact (E 1)]].
 cbn [rename_formula];apply and_intro;[apply symmetry;exact (E 2)|apply and_intro;[eapply transitivity;[apply symmetry;exact (E 6)|exact (E 3)]|apply and_intro;eapply transitivity;[apply symmetry;exact (E 7)|exact (E 4)|apply symmetry;exact (E 8)|exact (E 5)]]].
Qed.
Definition exact_action (p s:fs) k x e:=And (Eq(s 0) Zero)(And (Eq(s 1) Zero)(And (Eq(Succ(s 2))(p 14))(And (Eq(s 3)(p 17))(And (Eq(s 4) k)(And (Eq(s 5) x)(And (Eq(s 6) e)(Eq(s 8) Zero))))))).
Theorem identify G p d w n u a s k x e (M:derives G (seed p))(O:derives G (selected p d w n u a s))(B:derives G (Le(Succ w)(Exp(width(p 12)))))(W:derives G (Eq w(code k x e))):derives G (exact_action p s k x e).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ O)) as digits;pose proof (and_left _ _ _ (and_left _ _ _ O)) as prior.
 pose proof (ArithmeticSingletonActionWord.selecting _ _ _ _ _ _ _ _ _ _ _ digits B) as hit;pose proof (and_left _ _ _ hit) as time.
 assert (P:derives G (track p (width(p 12)) Zero (s 1)(p 14)(p 15)(p 16)(Succ(s 2))(var(s 3))(p 16))) by (eapply ArithmeticFactTransport.transport;[|exact prior];repeat first [split|exact tt|apply eq_reflexivity|exact time]).
 pose proof (and_left _ _ _ M) as F;pose proof (empty _ _ _ _ _ _ _ _ _ _ ltac:(get F) P) as nil;pose proof (and_left _ _ _ nil) as word.
 pose proof (ArithmeticSingletonActionWord.at_zero G (width(p 12))(s 0)(s 1)(s 4)(s 5)(s 6) time word) as one.
 assert (same:derives G (Eq (code(s 4)(s 5)(s 6))(code k x e))) by (eapply transitivity;[apply symmetry;exact one|eapply transitivity;[apply symmetry;get hit|exact W]]).
 pose proof (ArithmeticSingletonActionWord.identify _ _ _ _ _ _ _ same) as components.
 apply and_intro;[exact time|apply and_intro;[exact word|apply and_intro;[get nil|apply and_intro;[eapply ArithmeticTreeDeductions.unary_injective;eapply transitivity;[get nil|get M]|apply and_intro;[get components|apply and_intro;[get components|apply and_intro;[get components|get hit]]]]]]].
Qed.
End ArithmeticRouteFirstSelection.
Print Assumptions ArithmeticRouteFirstSelection.identify.

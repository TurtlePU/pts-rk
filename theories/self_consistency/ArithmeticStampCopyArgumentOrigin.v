(** Repeatedly inserting the original shifted argument preserves its guarded
    binders. It contributes no occurrence at indices introduced along the path. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticSelectedGap ArithmeticSelectedGapSyntax ArithmeticGuardedShift ArithmeticGuardedShiftSyntax.
Module ArithmeticStampCopyArgumentOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax.
Theorem guarded G p j x (T:tables G p) (O:derives G (shifted p j x)):derives G (targetG p j x (p 18)).
Proof. pose (q:=arg p j Zero);eapply (ArithmeticGuardedShift.prove G q (p 26) (p 19) (p 17) (p 18) (p 27) (p 28) Zero x);[exact (arg_rank T)|exact (guard_tables _ _ _ T)|exact (arg_stamp T)|apply and_intro;[exact (arg_guard T)|exact O]]. Qed.
Theorem fresh G p j x i g (T:tables G p) (O:derives G (shifted p j x)) (I:derives G (Le (Succ i) j)) (B:derives G (Le g (p 0))):derives G (targetS p j i x (p 18) g).
Proof. pose (q:=arg p j g);eapply (ArithmeticSelectedGap.prove G q (p 26) (p 19) (p 17) (p 18) (p 27) (p 28) Zero i x);[exact (arg_rank T)|exact (gap_tables _ _ _ _ T B)|exact (arg_stamp T)|apply and_intro;[apply zero|apply and_intro;[eapply right_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|exact I]|exact O]]]. Qed.
Theorem hit G mode p n c l k j i x u a (T:tables G p) (H:derives G (input mode p n (unary TVar c) l k j i x u a))
 (N:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) Natural [c;k])) (E:derives G (Eq x u)):derives G (out mode p j i u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ (and_right _ _ _ z)) as cp.
 pose proof (ArithmeticStampCopyViews.selected_variable G (p 20) (p 21) (p 34) (p 35) (p 4) (p 5) (p 18) k c l a (copy_syntax T) (syntax T) (copy_model T) cp N) as same.
 eapply (ArithmeticStampCopyLexicalFrame.update G mode p j i x u (p 18) a E same);destruct mode.
 - exact (guarded G p j x T off).
 - pose proof (and_right _ _ _ H) as pr;eapply fresh;[exact T|exact off|eapply and_left;eapply and_right;exact pr|eapply and_left;do 2 eapply and_right;exact pr].
Qed.
End ArithmeticStampCopyArgumentOrigin.
Print Assumptions ArithmeticStampCopyArgumentOrigin.hit.

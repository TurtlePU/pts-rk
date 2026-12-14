(** The literal substitution preserves the guard of every surviving binder
    and every binder copied from its original argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionNodeData ArithmeticGuardedStampViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren ArithmeticStampCopyLexicalNodeRows ArithmeticStampCopyLexicalInduction ArithmeticStampCopySelected.
Module ArithmeticStampCopyGuarded.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren.ArithmeticStampCopyLexicalChildren.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Definition at_grade (p:nat->term) g i:=match i with 8=>g|_=>p i end.
Definition choose G p g (T:tables G p):tables G (at_grade p g).
Proof. destruct T;constructor;first [assumption|exact advance0]. Defined.
Definition body G p v s k j y u a (F:state G true p (Binder v) s) (H:derives G (core p (Succ(s 1)) (s 3) (s 5) (Succ k) (Succ j) y u a))
 (S:derives G (sourceS p (Succ(s 1)) Zero (s 3) (s 5) (s 10))):derives G (targetS p (Succ j) Zero u a (s 10)).
Proof.
 pose (q:=at_grade p (s 10));pose (T:=choose G p (s 10) (graphs F)).
 assert (rk:derives G (entry q (s 0) (Succ(s 1)) (s 3) (s 5) (s 7) (s 9))) by (destruct v;exact (snd (premises F))).
 eapply (ArithmeticStampCopySelected.preserve G q (s 0) (Succ(s 1)) (s 3) (s 5) (s 7) (s 9) (Succ k) (Succ j) Zero y u a T rk).
 apply and_intro;[exact H|apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply and_intro;[apply (locals F 10);destruct v;cbn;lia|exact S]]]].
Defined.
Definition assemble b v:assembly true b v.
Proof.
 intros G p s k j i x u a x1 x2 y l r F H O C;set (z:=shape b v);set(q:=node z);fold z q in F,H,O,C|-*.
 pose proof (child_cores G true p b v s k j i x u a x1 x2 y l r F H O C) as cores;pose proof (and_right _ _ _ H) as old.
 assert (views:derives G (And (sourceG p (s 1) (s 2) (s 4)) (And (sourceG p (next q (s 1)) (s 3) (s 5)) (if b then sourceS p (Succ(s 1)) Zero (s 3) (s 5) (s 10) else Eq Zero Zero)))).
 { unfold q,z;destruct b,v;first [eapply (ArithmeticGuardedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ true);[exact (body_guard (graphs F))|exact old]|eapply (ArithmeticGuardedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ false);[exact (body_guard (graphs F))|exact old]|pose proof (ArithmeticGuardedStampViews.application G (p 11) (p 12) (p 15) (s 1) (s 2) (s 3) (s 4) (s 5) (s 10) (body_guard (graphs F)) old) as w;apply and_intro;[exact (and_left _ _ _ w)|apply and_intro;[exact (and_right _ _ _ w)|apply eq_reflexivity]]]. }
 assert (lc:derives G (targetG p j x1 l)).
 { eapply (use G true p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag z s) k j Zero x x1 l (zero G _));[unfold z;destruct b,v;exact (fst (mapped F))|apply and_intro;[eapply and_left;exact cores|eapply and_left;exact views]]. }
 assert (rc:derives G (targetG p (next q j) x2 r)).
 { eapply (use G true p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag z s) (next q k) (next q j) Zero y x2 r (zero G _));[unfold q,z;destruct b,v;exact (snd (mapped F))|apply and_intro;[eapply and_right;exact cores|eapply and_left;eapply and_right;exact views]]. }
 assert (guarded:derives G (if b then targetS p (Succ j) Zero x2 r (s 10) else Eq Zero Zero)).
 { destruct b;[|apply eq_reflexivity];eapply (body G p v s k j y x2 r F);[destruct v;exact (and_right _ _ _ cores)|do 2 eapply and_right;exact views]. }
 eapply (update G true p j i _ u _ a (symmetry _ _ _ (and_left _ _ _ O)) (symmetry _ _ _ (and_left _ _ _ C)));exact (ArithmeticStampCopyLexicalNodeRows.guard G p b v s j x1 x2 l r (graphs F) (ArithmeticStampCopyLexicalNodeRows.prices G true p b v s k j i x u a x1 x2 y l r F H O C) lc rc guarded).
Qed.
Theorem preserve G p d n t l g h k j x u a (T:tables G p) (O:derives G (entry p d n t l g h)) (H:derives G (core p n t l k j x u a)) (S:derives G (sourceG p n t l)):derives G (targetG p j u a).
Proof. exact (ArithmeticStampCopyLexicalInduction.run G true p d n t l g h k j Zero x u a T O (zero G _) (and_intro _ _ _ H S) assemble). Qed.
End ArithmeticStampCopyGuarded.
Print Assumptions ArithmeticStampCopyGuarded.preserve.

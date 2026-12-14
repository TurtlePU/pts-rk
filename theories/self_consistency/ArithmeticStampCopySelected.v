(** Substitution preserves a lower selected binder index in its actual
    copied label. The shifted argument contributes no occurrence there. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionNodeData ArithmeticSelectedStampViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren ArithmeticStampCopyLexicalNodeRows ArithmeticStampCopyLexicalInduction ArithmeticStampCopyOriginalLeaves.
Module ArithmeticStampCopySelected.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren.ArithmeticStampCopyLexicalChildren.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Definition index_small G p n t l k j i x u a (H:derives G (input false p n t l k j i x u a)):derives G (Le i (width p)).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ctr))) as op.
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;eapply and_left;eapply and_right;exact H|eapply transitive;[exact (raw_bound _ _ _ _ _ _ op 0)|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition next_low G q i k (A:derives G (Le (Succ i) k)):derives G (Le (Succ(next q i)) (next q k)).
Proof. destruct q;first [apply ArithmeticSuccessorDeductions.successor_monotone;exact A|exact A]. Defined.
Definition assemble b v:assembly false b v.
Proof.
 intros G p s k j i x u a x1 x2 y l r F H O C;set (z:=shape b v);set(q:=node z);fold z q in F,H,O,C|-*.
 pose proof (child_cores G false p b v s k j i x u a x1 x2 y l r F H O C) as cores;
 pose proof (and_right _ _ _ H) as pr;pose proof (and_left _ _ _ pr) as ik;pose proof (and_right _ _ _ pr) as pr';pose proof (and_left _ _ _ pr') as ij;pose proof (and_right _ _ _ pr') as pr'';pose proof (and_left _ _ _ pr'') as gb;pose proof (and_right _ _ _ pr'') as src.
 assert (views:derives G (And (sourceS p (s 1) i (s 2) (s 4) (p 8)) (sourceS p (next q (s 1)) (next q i) (s 3) (s 5) (p 8)))).
 { unfold z,q;destruct b,v;first [eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ true);[exact (body_select (graphs F))|exact src]|eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ false);[exact (body_select (graphs F))|exact src]|eapply ArithmeticSelectedStampViews.application;[exact (body_select (graphs F))|exact src]]. }
 assert (li:derives G (input false p (s 1) (s 2) (s 4) k j i x x1 l)) by (apply and_intro;[eapply and_left;exact cores|apply and_intro;[exact ik|apply and_intro;[exact ij|apply and_intro;[exact gb|eapply and_left;exact views]]]]).
 assert (ri:derives G (input false p (next q (s 1)) (s 3) (s 5) (next q k) (next q j) (next q i) y x2 r)) by (apply and_intro;[eapply and_right;exact cores|apply and_intro;[apply next_low;exact ik|apply and_intro;[apply next_low;exact ij|apply and_intro;[exact gb|eapply and_right;exact views]]]]).
 assert (lc:derives G (targetS p j i x1 l (p 8))).
 { eapply (use G false p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag z s) k j i x x1 l (index_small _ _ _ _ _ _ _ _ _ _ _ li));[unfold z;destruct b,v;exact (fst (mapped F))|exact li]. }
 assert (rc:derives G (targetS p (next q j) (next q i) x2 r (p 8))).
 { eapply (use G false p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag z s) (next q k) (next q j) (next q i) y x2 r (index_small _ _ _ _ _ _ _ _ _ _ _ ri));[unfold q,z;destruct b,v;exact (snd (mapped F))|exact ri]. }
 pose proof (ArithmeticStampCopyOriginalLeaves.select_bounds _ _ _ _ _ _ _ _ _ _ _ H) as prices.
 eapply (update G false p j i _ u _ a (symmetry _ _ _ (and_left _ _ _ O)) (symmetry _ _ _ (and_left _ _ _ C)));exact (ArithmeticStampCopyLexicalNodeRows.select G p b v s j i x1 x2 l r (graphs F) (ArithmeticStampCopyLexicalNodeRows.prices G false p b v s k j i x u a x1 x2 y l r F H O C) (and_left _ _ _ prices) (and_right _ _ _ prices) lc rc).
Qed.
Theorem preserve G p d n t l g h k j i x u a (T:tables G p) (O:derives G (entry p d n t l g h)) (H:derives G (input false p n t l k j i x u a)):derives G (targetS p j i u a (p 8)).
Proof. exact (ArithmeticStampCopyLexicalInduction.run G false p d n t l g h k j i x u a T O (index_small _ _ _ _ _ _ _ _ _ _ _ H) H assemble). Qed.
End ArithmeticStampCopySelected.
Print Assumptions ArithmeticStampCopySelected.preserve.

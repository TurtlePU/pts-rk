(** When a substitution crosses a binder, both the output selector and
    the surviving input selector advance once; annotations stay at the
    original depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticSelectedStampViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren ArithmeticStampCopyLexicalNodeRows ArithmeticStampCopyAmbientSyntax ArithmeticStampCopyChildrenAt ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyAmbientNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyAmbientSyntax.ArithmeticStampCopyAmbientSyntax ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation raw:=ArithmeticStampCopyLexicalChildren.raw.
Local Abbreviation labels:=ArithmeticStampCopyLexicalChildren.labels.
Definition next_index G p q j:derives G (Eq (index p (next q j)) (next q (index p j))).
Proof. destruct q;first [apply arithmetic,addition_successor|apply eq_reflexivity]. Defined.
Definition body_index G p q j:derives G (Eq (next q (Succ(index p j))) (Succ(index p (next q j)))).
Proof. destruct q;first [apply successor,symmetry,arithmetic,addition_successor|apply eq_reflexivity]. Defined.
Definition next_bound G q s t (I:derives G (Le s t)):derives G (Le (next q s) (next q t)).
Proof. destruct q;first [apply ArithmeticSuccessorDeductions.successor_monotone;exact I|exact I]. Defined.
Definition assemble G p b v s k j x u a x1 x2 y l r (F:frame G motive p (shape b v) s)
 (H:derives G (input p (s 1) (source (shape b v) s) (stamp (shape b v) s) k j x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (C:derives G (labels p b v s k a l r)):derives G (out p j u a).
Proof.
 pose (z:=shape b v);pose(q:=node z);fold z q in F,H,O,C|-*.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ H) as pf;pose proof (and_left _ _ _ pf) as seed;pose proof (and_left _ _ _ (and_right _ _ _ pf)) as ik;pose proof (and_right _ _ _ (and_right _ _ _ pf)) as src.
 pose proof (ArithmeticStampCopyLexicalChildren.cores G motive p b v s k j x u a x1 x2 y l r F ctr O C) as cores.
 assert (views:derives G (And (sourceS p (s 1) (Succ(index p j)) (s 2) (s 4) (p 8)) (sourceS p (next q (s 1)) (next q (Succ(index p j))) (s 3) (s 5) (p 8)))).
 { unfold z,q;destruct b,v;first [eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ true);[exact (body_select (graphs F))|exact src]|eapply (ArithmeticSelectedStampViews.binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ false);[exact (body_select (graphs F))|exact src]|eapply ArithmeticSelectedStampViews.application;[exact (body_select (graphs F))|exact src]]. }
 assert (li:derives G (input p (s 1) (s 2) (s 4) k j x x1 l)) by (apply and_intro;[eapply and_left;exact cores|apply and_intro;[exact seed|apply and_intro;[exact ik|eapply and_left;exact views]]]).
 assert (ri:derives G (input p (next q (s 1)) (s 3) (s 5) (next q k) (next q j) y x2 r)).
 { apply and_intro;[eapply and_right;exact cores|apply and_intro;[exact seed|apply and_intro]].
   - eapply right_equality;[apply symmetry,next_index|apply next_bound;exact ik].
   - eapply ArithmeticFactTransport.transport;[|eapply and_right;exact views];repeat split;first [apply eq_reflexivity|apply body_index|exact tt]. }
 assert (lc:derives G (out p j x1 l)) by (eapply (use G p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag z s) k j x x1 l);[unfold z;destruct b,v;exact (fst (mapped F))|exact li]).
 assert (rc:derives G (out p (next q j) x2 r)) by (eapply (use G p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag z s) (next q k) (next q j) y x2 r);[unfold q,z;destruct b,v;exact (snd (mapped F))|exact ri]).
 pose proof (bounds _ _ _ _ _ _ _ _ _ _ H) as bb.
 eapply (update G false p j (index p j) _ u _ a (symmetry _ _ _ (and_left _ _ _ O)) (symmetry _ _ _ (and_left _ _ _ C))).
 eapply (ArithmeticStampCopyLexicalNodeRows.select G p b v s j (index p j) x1 x2 l r (graphs F) (ArithmeticStampCopyLexicalNodeRows.costs G motive p b v s k j x u a x1 x2 y l r F ctr O C) (and_left _ _ _ bb) (and_right _ _ _ bb) lc).
 eapply ArithmeticFactTransport.transport;[|exact rc];repeat split;first [apply eq_reflexivity|apply next_index|exact tt].
Qed.
Theorem run G p b v s k j x u a (F:frame G motive p (shape b v) s) (H:derives G (input p (s 1) (source (shape b v) s) (stamp (shape b v) s) k j x u a)):derives G (out p j u a).
Proof.
 eapply (ArithmeticStampCopyChildrenAt.observe G p b v s k j x u a);[exact (graphs F)|exact (and_left _ _ _ H)|].
 intros K f x1 x2 y l r w O C;rewrite out_ren;pose proof (w _ H) as h;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h.
 exact (assemble K (ren f p) b v (ren f s) _ _ _ _ _ x1 x2 y l r (frame_move G motive p (shape b v) s K f w F) h O C).
Qed.
End ArithmeticStampCopyAmbientNodes.
Print Assumptions ArithmeticStampCopyAmbientNodes.run.

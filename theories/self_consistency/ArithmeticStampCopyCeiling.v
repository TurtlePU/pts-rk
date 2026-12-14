(** No replacement occurrence creates a larger grade. Retained constructors
    use the two actual copied children and a hit uses the original argument's
    grade bound after its actual offset. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren ArithmeticStampCopyChildrenAt ArithmeticStampCopyCeilingSyntax ArithmeticStampCopyCeilingRows ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCopyCeiling.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame ArithmeticStampCopyCeilingSyntax.ArithmeticStampCopyCeilingSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation raw:=ArithmeticStampCopyLexicalChildren.raw.
Local Abbreviation labels:=ArithmeticStampCopyLexicalChildren.labels.
Local Abbreviation core:=ArithmeticStampCopyLexicalSyntax.core.
Definition assemble G p b v s k j x u a x1 x2 y l r (F:frame G motive p (shape b v) s) (Ce:ceilings G p)
 (H:derives G (input p (s 1) (source (shape b v) s) (stamp (shape b v) s) k j x u a))
 (O:derives G (raw p b v s k x u x1 x2 y)) (C:derives G (labels p b v s k a l r)):derives G (out p u a).
Proof.
 pose (z:=shape b v);pose (q:=node z);fold z q in H,F,O,C|-*.
 pose proof (ArithmeticStampCopyLexicalChildren.cores G motive p b v s k j x u a x1 x2 y l r F (and_left _ _ _ H) O C) as cores.
 pose proof (ArithmeticRankedLabelViews.view G (p 37) (p 38) (p 36) z s (body_model Ce) (and_right _ _ _ H)) as w;pose proof (and_right _ _ _ (and_right _ _ _ w)) as ch.
 assert (lc:derives G (out p x1 l)).
 { eapply (use G p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag z s) k j x x1 l);[unfold z;destruct b,v;exact (fst (mapped F))|apply and_intro;[eapply and_left;exact cores|unfold z in ch;destruct b,v;exact (and_left _ _ _ ch)]]. }
 assert (rc:derives G (out p x2 r)).
 { eapply (use G p (s 0) (next q (s 1)) (s 3) (s 5) (s 7) (second_flag z s) (next q k) (next q j) y x2 r);[unfold q,z;destruct b,v;exact (snd (mapped F))|apply and_intro;[eapply and_right;exact cores|unfold z in ch;destruct b,v;exact (and_right _ _ _ ch)]]. }
 eapply (ArithmeticStampCopyCeilingRows.install G p z s k j x u a x1 x2 l r Ce H);unfold z;destruct b,v;first [exact (and_left _ _ _ O)|apply symmetry;exact (and_left _ _ _ C)|apply and_intro;assumption].
Qed.
Definition node_row G p b v s k j x u a (F:frame G motive p (shape b v) s) (C:ceilings G p)
 (H:derives G (input p (s 1) (source (shape b v) s) (stamp (shape b v) s) k j x u a)):derives G (out p u a).
Proof. eapply (ArithmeticStampCopyChildrenAt.observe G p b v s k j x u a);[exact (graphs F)|exact (and_left _ _ _ H)|].
 intros K f x1 x2 y l r w O CP;rewrite out_ren;pose proof (w _ H) as h;rewrite input_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in h.
 exact (assemble K (ren f p) b v (ren f s) _ _ _ _ _ x1 x2 y l r (frame_move G motive p (shape b v) s K f w F) (lift _ _ _ _ w C) h O CP). Qed.
Definition align G p n t l n' t' l' k j x u a (en:derives G (Eq n n')) (et:derives G (Eq t t')) (el:derives G (Eq l l')) (H:derives G (input p n t l k j x u a)):derives G (input p n' t' l' k j x u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_right _ _ _ z) as z'.
 apply and_intro.
 - apply and_intro;[eapply right_equality;[exact en|eapply and_left;exact ctr]|apply and_intro;[eapply and_left;exact z|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|eapply and_left;exact z'];repeat split;first [exact et|apply eq_reflexivity|exact tt].
   + eapply ArithmeticFactTransport.transport;[|eapply and_right;exact z'];repeat split;first [exact et|exact el|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|eapply and_right;exact H];repeat split;first [exact et|exact el|apply eq_reflexivity|exact tt].
Defined.
Definition literal G p r s k j x u a (F:frame G motive p r s) (C:ceilings G p)
 (H:derives G (input p (s 1) (source r s) (stamp r s) k j x u a)):derives G (out p u a).
Proof. destruct r as [b|b|b];[exact (ArithmeticStampCopyCeilingRows.leaf G p b s k j x u a (graphs F) C H)|exact (node_row G p true b s k j x u a F C H)|exact (node_row G p false b s k j x u a F C H)]. Defined.
Definition local G p (T:tables G p) (Ce:ceilings G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros r s d n t l g h B ed en et el eg eh C D I O;assert (F:frame G motive p r s).
 { constructor;[exact T|exact B| |exact D|exact I]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply introduce;intros K f v k j x u a H;pose proof (v _ et) as te;cbn [rename_formula] in te;rewrite ArithmeticRankStampShiftFrame.source_rename in te;pose proof (v _ el) as le;cbn [rename_formula] in le;rewrite ArithmeticRankStampShiftFrame.stamp_rename in le.
 exact (literal K (ren f p) r (ren f s) k j x u a (frame_move G motive p r s K f v F) (lift _ _ _ _ v Ce) (align _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (v _ en)) (symmetry _ _ _ te) (symmetry _ _ _ le) H)).
Defined.
Theorem preserve G p d n t l g h k j x u a (T:tables G p) (C:ceilings G p) (O:derives G (entry p d n t l g h)) (H:derives G (core p n t l k j x u a)) (B:derives G (before p t l)):
 derives G (out p u a).
Proof. eapply (use G p d n t l g h k j x u a);[eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact (body_rank T)|intros K f mv;exact (local K (ren f p) (ArithmeticStampCopyLexicalStorage.lift G p K f mv T) (lift G p K f mv C))|exact O]|apply and_intro;assumption]. Qed.
End ArithmeticStampCopyCeiling.
Print Assumptions ArithmeticStampCopyCeiling.preserve.

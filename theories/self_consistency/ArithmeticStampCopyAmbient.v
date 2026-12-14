(** A copied beta contractum retains every ambient selected grade shared
    by its two operands. The argument may be duplicated arbitrarily. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSelectedStampProgram ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyGuarded ArithmeticStampCopyAmbientSyntax ArithmeticStampCopyAmbientLeaves ArithmeticStampCopyAmbientNodes.
Module ArithmeticStampCopyAmbient.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame ArithmeticStampCopyAmbientSyntax.ArithmeticStampCopyAmbientSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation core:=ArithmeticStampCopyLexicalSyntax.core.
Definition align G p n t l n' t' l' k j x u a (en:derives G (Eq n n')) (et:derives G (Eq t t')) (el:derives G (Eq l l')) (H:derives G (input p n t l k j x u a)):derives G (input p n' t' l' k j x u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_right _ _ _ z) as z';pose proof (and_right _ _ _ H) as pf.
 apply and_intro.
 - apply and_intro;[eapply right_equality;[exact en|eapply and_left;exact ctr]|apply and_intro;[eapply and_left;exact z|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|eapply and_left;exact z'];repeat split;first [exact et|apply eq_reflexivity|exact tt].
   + eapply ArithmeticFactTransport.transport;[|eapply and_right;exact z'];repeat split;first [exact et|exact el|apply eq_reflexivity|exact tt].
 - apply and_intro;[eapply and_left;exact pf|apply and_intro;[eapply and_left;eapply and_right;exact pf|]].
   eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact pf];repeat split;first [exact en|exact et|exact el|apply eq_reflexivity|exact tt].
Defined.
Definition literal G p r s k j x u a (F:frame G motive p r s) (H:derives G (input p (s 1) (source r s) (stamp r s) k j x u a)):derives G (out p j u a).
Proof. destruct r as [b|b|b];[exact (ArithmeticStampCopyAmbientLeaves.run G p b s k j x u a (graphs F) H)|exact (ArithmeticStampCopyAmbientNodes.run G p true b s k j x u a F H)|exact (ArithmeticStampCopyAmbientNodes.run G p false b s k j x u a F H)]. Defined.
Definition local G p (T:tables G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros r s d n t l g h B ed en et el eg eh C D I O;assert (F:frame G motive p r s).
 { constructor;[exact T|exact B| |exact D|exact I]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply introduce;intros K f v k j x u a H;pose proof (v _ et) as te;cbn [rename_formula] in te;rewrite ArithmeticRankStampShiftFrame.source_rename in te;pose proof (v _ el) as le;cbn [rename_formula] in le;rewrite ArithmeticRankStampShiftFrame.stamp_rename in le.
 exact (literal K (ren f p) r (ren f s) k j x u a (frame_move G motive p r s K f v F) (align _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (v _ en)) (symmetry _ _ _ te) (symmetry _ _ _ le) H)).
Defined.
Theorem preserve G p d n t l g h k j x u a (T:tables G p) (O:derives G (entry p d n t l g h)) (H:derives G (input p n t l k j x u a)):derives G (out p j u a).
Proof. eapply (use G p d n t l g h k j x u a);[eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact (body_rank T)|intros K f mv;exact (local K (ren f p) (lift G p K f mv T))|exact O]|exact H]. Qed.
Definition at_index (p:fs) i g (j:nat):=match j with 8=>g|36=>i|_=>p j end.
Definition choose G p i g (T:tables G p):tables G (at_index p i g).
Proof. destruct T;constructor;assumption. Defined.
Theorem initial G p d n t l g h k x u a i v (T:tables G p) (O:derives G (entry p d n t l g h))
 (H:derives G (core p n t l k Zero x u a)) (K:derives G (Le k i)) (I:derives G (Le i (p 19))) (V:derives G (Le v (p 0)))
 (A:derives G (ArithmeticSelectedStampProgram.selected (p 30) (p 29) (p 19) i (p 17) (p 18) v))
 (S:derives G (sourceS p n (Succ i) t l v)):
 derives G (ArithmeticSelectedStampProgram.selected (p 10) (p 9) (p 19) i u a v).
Proof.
 pose (q:=at_index p i v);assert (old:derives G (input q n t l k Zero x u a)).
 { apply and_intro;[exact H|apply and_intro;[apply and_intro;[exact I|apply and_intro;[exact V|exact A]]|apply and_intro;[eapply right_equality;[apply symmetry,arithmetic,addition_zero|exact K]|]]].
   eapply ArithmeticFactTransport.transport;[|exact S];repeat split;first [apply eq_reflexivity|apply successor,symmetry,arithmetic,addition_zero|exact tt]. }
 pose proof (preserve G q d n t l g h k Zero x u a (choose G p i v T) O old) as v0;eapply ArithmeticFactTransport.transport;[|exact v0];repeat split;first [apply arithmetic,addition_zero|apply eq_reflexivity|exact tt].
Qed.
Theorem beta G p d n t l g h x u a i v (T:tables G p) (O:derives G (entry p d n t l g h))
 (H:derives G (core p n t l Zero Zero x u a)) (I:derives G (Le i (p 19))) (V:derives G (Le v (p 0)))
 (A:derives G (ArithmeticSelectedStampProgram.selected (p 30) (p 29) (p 19) i (p 17) (p 18) v))
 (S:derives G (sourceS p n (Succ i) t l v)):
 derives G (ArithmeticSelectedStampProgram.selected (p 10) (p 9) (p 19) i u a v).
Proof. exact (initial G p d n t l g h Zero x u a i v T O H (zero G i) I V A S). Qed.
End ArithmeticStampCopyAmbient.
Print Assumptions ArithmeticStampCopyAmbient.beta.

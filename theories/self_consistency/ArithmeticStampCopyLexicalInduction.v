(** Course-of-values induction for both lexical properties of a copied
    decoration. The two original raw observers retain their independent bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame ArithmeticStampCopyOriginalLeaves ArithmeticStampCopyLexicalChildren.
Module ArithmeticStampCopyLexicalInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalFrame.ArithmeticStampCopyLexicalFrame ArithmeticStampCopyLexicalChildren.ArithmeticStampCopyLexicalChildren.
Definition align G mode p n t l n' t' l' k j i x u a (en:derives G (Eq n n')) (et:derives G (Eq t t')) (el:derives G (Eq l l')) (H:derives G (input mode p n t l k j i x u a)):derives G (input mode p n' t' l' k j i x u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_right _ _ _ z) as z';pose proof (and_right _ _ _ H) as profile0.
 apply and_intro.
 - apply and_intro;[eapply right_equality;[exact en|eapply and_left;exact ctr]|apply and_intro;[eapply and_left;exact z|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|eapply and_left;exact z'];repeat split;first [exact et|apply eq_reflexivity|exact tt].
   + eapply ArithmeticFactTransport.transport;[|eapply and_right;exact z'];repeat split;first [exact et|exact el|apply eq_reflexivity|exact tt].
 - destruct mode.
   + eapply ArithmeticFactTransport.transport;[|exact profile0];repeat split;first [exact en|exact et|exact el|exact tt].
   + apply and_intro;[eapply and_left;exact profile0|apply and_intro;[eapply and_left;eapply and_right;exact profile0|apply and_intro;[eapply and_left;do 2 eapply and_right;exact profile0|]]].
     eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact profile0];repeat split;first [exact en|exact et|exact el|apply eq_reflexivity|exact tt].
Defined.
Definition literal G mode p r s k j i x u a (F:state G mode p r s) (H:derives G (input mode p (s 1) (source r s) (stamp r s) k j i x u a))
 (go:forall b v,assembly mode b v):derives G (out mode p j i u a).
Proof. destruct r as [bit|bit|bit];[exact (ArithmeticStampCopyOriginalLeaves.run G mode p bit s k j i x u a (graphs F) H)|exact (open_node _ _ _ true bit _ _ _ _ _ _ _ F H (go true bit))|exact (open_node _ _ _ false bit _ _ _ _ _ _ _ F H (go false bit))]. Defined.
Definition local G mode p (T:tables G p) (go:forall b v,assembly mode b v):ArithmeticRankedOccurrenceInduction.local G (motive mode) p.
Proof.
 intros r s d n t l g h B ed en et el eg eh C D I O;assert (F:state G mode p r s).
 { constructor;[exact T|exact B| |exact D|exact I]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply introduce;intros K f v k j i x u a H;pose proof (v _ et) as te;cbn [rename_formula] in te;rewrite ArithmeticRankStampShiftFrame.source_rename in te;pose proof (v _ el) as le;cbn [rename_formula] in le;rewrite ArithmeticRankStampShiftFrame.stamp_rename in le.
 exact (literal K mode (ren f p) r (ren f s) k j i x u a (move G mode p r s K f v F) (align _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (v _ en)) (symmetry _ _ _ te) (symmetry _ _ _ le) H) go).
Defined.
Theorem run G mode p d n t l g h k j i x u a (T:tables G p) (O:derives G (entry p d n t l g h)) (I:derives G (Le i (width p))) (H:derives G (input mode p n t l k j i x u a))
 (go:forall b v,assembly mode b v):derives G (out mode p j i u a).
Proof. eapply (use G mode p d n t l g h k j i x u a I);[eapply (ArithmeticRankedOccurrenceInduction.run G (motive mode) p);[exact (body_rank T)|intros K f mv;exact (local K mode (ren f p) (lift G p K f mv T) go)|exact O]|exact H]. Qed.
End ArithmeticStampCopyLexicalInduction.
Print Assumptions ArithmeticStampCopyLexicalInduction.run.

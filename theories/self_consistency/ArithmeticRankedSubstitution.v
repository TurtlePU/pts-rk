(** The exact Substitute operation on a stamped subject. Every occurrence of
    the selected free variable receives the same independently shifted
    argument; constructor and occurrence induction impose no linearity bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSelectedStampProgram ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionLeaves ArithmeticRankedSubstitutionNodes.
Module ArithmeticRankedSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest.ArithmeticRankedSubstitutionRequest.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation op:=ArithmeticRankedSubstitutionResult.output.
Lemma op_bind p x m u g h:op (sub (replace_zero x) (ren S p)) m u g h=op p m u g h.
Proof. apply output_ext;intro i;apply instantiate_shift_term. Qed.
Definition change G p m u g h e a (E:derives G (Eq g e)) (H:derives G (Eq h a)) (F:derives G (op p m u g h)):derives G (op p m u e a).
Proof.
 pose proof (eq_subst G g e (op (ren S p) (shift_term m) (shift_term u) (Var 0) (shift_term h))) as eg;unfold inst in eg;rewrite !output_subst in eg;
 rewrite !op_bind in eg;cbn [subst_term replace_zero] in eg;rewrite !instantiate_shift_term in eg.
 pose proof (eq_subst G h a (op (ren S p) (shift_term m) (shift_term u) (shift_term e) (Var 0))) as eh;unfold inst in eh;rewrite !output_subst in eh;
 rewrite !op_bind in eh;cbn [subst_term replace_zero] in eh;rewrite !instantiate_shift_term in eh;exact (eh H (eg E F)).
Defined.
Definition align G p r s d n t l k j m x u (F:state G p r s) (I:derives G (input p d n t l k j m x u))
 (ed:derives G (Eq (s 0) d)) (en:derives G (Eq (s 1) n)) (et:derives G (Eq (src r s) t)) (el:derives G (Eq (stamp r s) l)):request G p r s k j m x u.
Proof.
 constructor;[exact F|eapply left_equality;[apply symmetry;exact ed|eapply and_left;exact I]|eapply right_equality;[apply symmetry;exact en|eapply and_left;eapply and_right;exact I]| |eapply and_left;do 3 eapply and_right;exact I| |do 5 eapply and_right;exact I].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact I];repeat split;first [apply symmetry;assumption|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 4 eapply and_right;exact I];repeat split;first [apply symmetry;exact et|apply eq_reflexivity|exact tt].
Defined.
Definition literal G p r s k j m x u (F:request G p r s k j m x u):ArithmeticRankedSubstitutionRequest.output G p r s m u.
Proof. destruct r as [bit|bit|bit];[exact (ArithmeticRankedSubstitutionLeaves.run G p bit s k j m x u F)|exact (ArithmeticRankedSubstitutionNodes.run G p true bit s k j m x u F)|exact (ArithmeticRankedSubstitutionNodes.run G p false bit s k j m x u F)]. Defined.
Definition local G p (R:resources G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros r s d n t l g h B ed en et el eg eh T D I O.
 assert (F:state G p r s).
 { constructor;[exact R|exact B|exact T| |exact D|exact I]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply introduce;intros K f b k j m x u req. pose proof (b _ et) as ee;cbn [rename_formula] in ee;rewrite ArithmeticRankStampShiftFrame.source_rename in ee;pose proof (b _ el) as ll;cbn [rename_formula] in ll;rewrite ArithmeticRankStampShiftFrame.stamp_rename in ll.
 pose (q:=ren f p);pose (ss:=ren f s);pose proof (align K q r ss _ _ _ _ k j m x u (move G p r s K f b F) req (b _ ed) (b _ en) ee ll) as ask.
 pose proof (b _ eg) as gg;cbn [rename_formula] in gg;rewrite ArithmeticRankStampShiftFrame.grade_rename in gg;pose proof (b _ eh) as hh;cbn [rename_formula] in hh;rewrite ArithmeticRankStampShiftFrame.flag_rename in hh.
 exact (change K q m u _ _ _ _ gg hh (literal K q r ss k j m x u ask)).
Defined.
Theorem substitute G p d n t l g h k j m x u (M:derives G (model_at p)) (R:resources G p)
 (O:derives G (entry p d n t l g h)) (I:derives G (input p d n t l k j m x u)):
 derives G (op p m u g h).
Proof. eapply (use G p d n t l g h k j m x u);[eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact M|intros K f b;exact (local K (ren f p) (ArithmeticRankedSubstitutionFrame.lift G p K f b R))|exact O]|exact I]. Qed.
End ArithmeticRankedSubstitution.
Print Assumptions ArithmeticRankedSubstitution.substitute.

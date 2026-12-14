(** Once a rank row has been compacted, its hereditary numeric ceiling
    can be replayed at a fixed width independent of its previous observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticRankedCompactRows ArithmeticStampCeilingRows ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStampCeilingCompaction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation ceil:=ArithmeticRankedLabelCeiling.model.
Definition size B V:=ArithmeticStampCeilingRows.size (Add B V).
Lemma size_ren B V f:rename_term f (size B V)=size (rename_term f B) (rename_term f V).
Proof. unfold size,ArithmeticStampCeilingRows.size,ArithmeticRankedLabelCeiling.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition slots (V Z R m B A H W Q:term) (i:nat):=match i with 0=>V|1=>Z|2=>R|3=>m|4=>B|5=>A|6=>H|7=>W|_=>Q end.
Definition action (p:fs) (d n t l g h:term):=Imp (act (p 6) (p 5) (p 4) t l) (act (p 8) (p 7) (p 4) t l).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply bounded_imp;apply ArithmeticCheckerFacts.fact_bounded))
 (fun p q d n t l g h E=>ltac:(unfold action;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [rename_formula];rewrite !ArithmeticRankedLabelCeiling.actual_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [subst_formula];rewrite !ArithmeticRankedLabelCeiling.actual_subst;reflexivity)).
Definition local G p (M:derives G (ceil (p 5) (p 6))) (Q:derives G (ceil (p 7) (p 8))) (U:derives G (Le (size (p 4) (p 0)) (p 7))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h fields ed en et el eg eh checks rows smaller O;apply imp_intro.
 match goal with |-derives (?D::?J) _=>pose proof (here J D) as old;set (K:=D::J) end.
 assert (c:derives K (act (p 6) (p 5) (p 4) (source k s) (stamp k s))) by (eapply ArithmeticFactTransport.transport;[|exact old];repeat split;first [apply eq_reflexivity|apply symmetry,under;exact et|apply symmetry,under;exact el|exact tt]).
 pose proof (ArithmeticRankedLabelViews.view _ _ _ _ k s (under _ _ _ M) c) as view;pose proof (and_right _ _ _ (and_right _ _ _ view)) as C.
 assert (children:derives K (ArithmeticRankedLabelViews.children (p 8) (p 7) (p 4) k s)).
 { destruct k as [[]|[]|[]];try apply eq_reflexivity;destruct smaller as [L R];(apply and_intro;[eapply imp_elim;[apply under;exact L|eapply and_left;exact C]|eapply imp_elim;[apply under;exact R|eapply and_right;exact C]]). }
 assert (pay:derives G (Le (ArithmeticRankedLabelCeiling.query (p 4) (source k s) (stamp k s)) (p 7))).
 { eapply ArithmeticStampCeilingRows.pay;[exact U|apply ArithmeticAdditionCancellation.extend_right| |].
   - eapply left_equality;[apply symmetry;exact et|eapply transitive;[exact (ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 2 O)|apply ArithmeticDigitBounds.extend_left]].
   - eapply left_equality;[apply symmetry;exact el|eapply transitive;[exact (ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 3 O)|apply ArithmeticDigitBounds.extend_left]]. }
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticStampCeilingRows.install K (p 7) (p 8) (p 4) k s (under _ _ _ Q) (under _ _ _ pay) (and_left _ _ _ view) (and_left _ _ _ (and_right _ _ _ view)) children)];repeat split;first [apply eq_reflexivity|apply under;exact et|apply under;exact el|exact tt].
Defined.
Theorem compact G V Z R m B A H W Q d n t l g h (M:derives G (model V R m Z)) (E:derives G (fact Z V d n t l g h)) (C:derives G (ceil A H)) (O:derives G (act H A B t l))
 (N:derives G (ceil W Q)) (U:derives G (Le (size B V) W)):derives G (act Q W B t l).
Proof. eapply imp_elim;[|exact O];eapply (ArithmeticRankedOccurrenceInduction.run G motive (slots V Z R m B A H W Q) d n t l g h);[exact M| |exact E].
 intros K f v;eapply local;[pose proof (v _ C) as a;rewrite ArithmeticRankedLabelCeiling.model_rename in a;exact a|pose proof (v _ N) as a;rewrite ArithmeticRankedLabelCeiling.model_rename in a;exact a|pose proof (v _ U) as a;cbn [rename_formula] in a;rewrite size_ren in a;exact a]. Qed.
End ArithmeticStampCeilingCompaction.
Print Assumptions ArithmeticStampCeilingCompaction.compact.

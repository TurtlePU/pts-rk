(** Only the hereditary ceiling on the numeral labels contributes to the
    size of a decoration. Its raw syntax can come from a later sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticRankStampBudget ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedLabelEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ceiling:=ArithmeticRankedLabelCeiling.actual.
Definition fits B t l:=ArithmeticRawExponentBudget.result Zero (ArithmeticNumericEnvelopes.ambient B) t l.
Definition slots (V Z R m W T B:term) (i:nat):=match i with 0=>V|1=>Z|2=>R|3=>m|4=>W|5=>T|_=>B end.
Definition action (p:fs) (d n t l g h:term):=Imp (ceiling (p 5) (p 4) (p 6) t l) (fits (p 6) t l).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|constructor]))
 (fun p q d n t l g h E=>ltac:(unfold action;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,fits;cbn [rename_formula];rewrite ArithmeticRankedLabelCeiling.actual_rename,ArithmeticRawExponentBudget.result_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,fits;cbn [subst_formula];rewrite ArithmeticRankedLabelCeiling.actual_subst,ArithmeticRawExponentBudget.result_subst;reflexivity)).
Definition replace G B t u l v (T:derives G (Eq t u)) (L:derives G (Eq l v)) (F:derives G (fits B t l)):derives G (fits B u v).
Proof. eapply ArithmeticRawExponentBudget.result_equal;eassumption. Defined.
Definition build G p k s (V:derives G (ArithmeticRankedLabelViews.row (p 5) (p 4) (p 6) k s))
 (I:ArithmeticRankedOccurrenceInduction.mapped G motive k p s):derives G (fits (p 6) (source k s) (stamp k s)).
Proof.
 destruct k as [[]|[]|[]].
 1-2:apply ArithmeticRankStampBudget.field;eapply and_left;exact V.
 all:destruct I as [L R];pose proof (and_right _ _ _ (and_right _ _ _ V)) as C;
 pose proof (imp_elim _ _ _ L (and_left _ _ _ C)) as A;pose proof (imp_elim _ _ _ R (and_right _ _ _ C)) as D.
 1-2:apply ArithmeticRankStampBudget.binder;first [exact A|exact D|eapply and_left;exact V|eapply and_left;eapply and_right;exact V].
 all:apply ArithmeticRankStampBudget.application;first [exact A|exact D|eapply and_left;exact V].
Defined.
Definition local G p (M:derives G (ArithmeticRankedLabelCeiling.model (p 4) (p 5))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h fields ed en et el eg eh test rows smaller O;apply imp_intro.
 match goal with |-derives (?D::?J) _=>pose proof (here J D) as lab;set (K:=D::J) end.
 assert (C:derives K (ceiling (p 5) (p 4) (p 6) (source k s) (stamp k s))) by
 (eapply ArithmeticFactTransport.transport;[|exact lab];split;[apply eq_reflexivity|split;[apply symmetry,under;exact et|split;[apply symmetry,under;exact el|exact tt]]]).
 assert (I:ArithmeticRankedOccurrenceInduction.mapped K motive k p s) by
 (destruct k as [[]|[]|[]];try exact tt;destruct smaller as [a b];split;apply under;assumption).
 eapply replace;[apply under;exact et|apply under;exact el|eapply build;[exact (ArithmeticRankedLabelViews.view _ _ _ _ k s (under _ _ _ M) C)|exact I]].
Defined.
Theorem bound G V Z R m W T B d n t l g h (M:derives G (model V R m Z))
 (E:derives G (fact Z V d n t l g h)) (N:derives G (ArithmeticRankedLabelCeiling.model W T))
 (C:derives G (ceiling T W B t l)):derives G (fits B t l).
Proof. eapply imp_elim;[|exact C];eapply (ArithmeticRankedOccurrenceInduction.run G motive (slots V Z R m W T B) d n t l g h);[exact M| |exact E].
 intros K f b;eapply local;pose proof (b _ N) as z;rewrite ArithmeticRankedLabelCeiling.model_rename in z;exact z. Qed.
End ArithmeticRankedLabelEnvelope.
Print Assumptions ArithmeticRankedLabelEnvelope.bound.

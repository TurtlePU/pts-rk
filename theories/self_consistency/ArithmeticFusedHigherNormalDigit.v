(** Every digit of an actual history that starts at a normal term is the
    original term, even when normality was established in another observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticMaximumFunctionality ArithmeticFactTransport ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation
 ArithmeticCheckerProgram ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryDescent ArithmeticFusedOuterPassLeaves.
Module ArithmeticFusedHigherNormalDigit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation rn:=rename_term.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition choice L M j name i t:=Or (digit L (Succ M)j name)(And (Le (Succ j)i)(Eq t name)).
Definition motive:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (ArithmeticRankedOccurrenceInduction.Motive (fun p i n t _ _ _=>choice (p 3)(p 0)(p 6)(p 7)i t) _ _ _ _).
 - intros;unfold choice;apply bounded_or;[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and;constructor].
 - intros;unfold choice;rewrite (H 3),(H 0),(H 6),(H 7);reflexivity.
 - intros;unfold choice;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity.
 - intros;unfold choice;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst;reflexivity.
Defined.
Definition fields (p:nat->term) n L k v j t (i:nat):=match i with 0=>p 0|1=>p 5|2=>n|3=>L|4=>k|5=>v|6=>j|_=>t end.
Definition select G L M j name i t (le:derives G (Le j i))(d:derives G (digit L (Succ M)i t))(same:derives G (Eq t name)):derives G (choice L M j name i t).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G i j)| |apply or_right,and_intro;[apply here|apply under;exact same]].
 apply or_left;eapply ArithmeticLambdaWorkerProfile.digit_value;[apply under;exact same|].
 eapply ArithmeticNormalHistoryTraversal.digit_index;[eapply ArithmeticMaximumFunctionality.antisymmetric;[apply here|apply under;exact le]|apply under;exact d].
Defined.
Theorem at_digit G N p n t v k L j (mn:derives G (conditions N))(mp:derives G (frame p))(fixed:derives G (nf N n t))
 (h:derives G (hist (p 0)(p 5)n t v k L))(idx:derives G (Le j k)):derives G (digit L (Succ(p 0))j t).
Proof.
 pose (s:=fields p n L k v j t).
 assert (advance:ArithmeticRankedHistoryDescent.rule G motive s).
 { intros J f m i a b hi da db step old.
   change (derives J (choice (rn f L)(rn f (p 0))(rn f j)(rn f t)(Succ i)a)) in old.
   change (derives J (choice (rn f L)(rn f (p 0))(rn f j)(rn f t)i b)).
   eapply or_elim;[exact old|apply or_left,here|].
   eapply select;[apply ArithmeticDiscreteOrder.reflects;eapply and_left;apply here|apply under;exact db|].
   pose proof (m _ mn) as mm;rewrite conditions_rename in mm;pose proof (m _ mp) as pm;rewrite frame_rename in pm.
   pose proof (m _ fixed) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0.
   apply symmetry;eapply (ArithmeticFusedOuterPassLeaves.fix_normal _ (rename_parameters f N)(ren f p)(rn f n)(rn f t)b);
   [apply under;exact mm|apply under;exact pm|apply under;exact nf0|apply or_right].
   eapply ArithmeticFactTransport.transport;[|apply under;exact step];repeat first [split|apply eq_reflexivity|solve [eapply and_right;apply here]|exact tt]. }
 pose (initial:=select G L (p 0)j t k t idx (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h)(eq_reflexivity _ _)).
 pose (out:=ArithmeticRankedHistoryDescent.descend G motive s t advance h initial).
 eapply or_elim;[exact out|apply here|apply false_elim].
 assert (no:derives _ (Eq (Succ j) Zero)) by (eapply forward;[apply arithmetic,order_zero|eapply and_left;apply here]).
 eapply imp_elim;[apply arithmetic,successor_nonzero|exact no].
Qed.
End ArithmeticFusedHigherNormalDigit.
Print Assumptions ArithmeticFusedHigherNormalDigit.at_digit.

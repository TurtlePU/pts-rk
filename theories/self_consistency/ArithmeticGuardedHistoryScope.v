(** Every actual digit of a scoped greedy history has a scope witness in
    one fixed finite syntax table. Its required size depends on the pass
    observer, uniformly in the index and in the number of sweeps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticMaximumFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticObservedPassScope ArithmeticParallelPassObservation
 ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryDescent.
Module ArithmeticGuardedHistoryScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation scope W T n t:=(fact T (Succ W) Scope [n;t]).
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Definition choice W T j z i n t:=Or (scope W T n z)(And (Le (Succ j) i)(scope W T n t)).
Definition physical:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (ArithmeticRankedOccurrenceInduction.Motive (fun p i n t _ _ _=>choice (p 7)(p 8)(p 6)(p 9)i n t) _ _ _ _).
 - intros;unfold choice;apply bounded_or;[apply fact_bounded|apply bounded_and;[constructor|apply fact_bounded]].
 - intros;unfold choice;f_equal;[rewrite (H 7),(H 8),(H 9)|rewrite (H 6),(H 7),(H 8)];reflexivity.
 - intros;unfold choice;cbn [rename_formula];rewrite !fact_rename;reflexivity.
 - intros;unfold choice;cbn [subst_formula];rewrite !fact_subst;reflexivity.
Defined.
Definition fields (p:nat->term) n L len v j W T z (i:nat):=match i with 0=>p 0|1=>p 5|2=>n|3=>L|4=>len|5=>v|6=>j|7=>W|8=>T|_=>z end.
Definition select G W T L base j z i n t (le:derives G (Le j i))(dz:derives G (digit L base j z))(dt:derives G (digit L base i t))(st:derives G (scope W T n t)):
 derives G (choice W T j z i n t).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G i j)| |apply or_right,and_intro;[apply here|apply under;exact st]].
 apply or_left;pose proof (ArithmeticMaximumFunctionality.antisymmetric _ i j (here _ _)(under _ _ _ le)) as ij.
 pose proof (ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ ij (under _ _ _ dt)) as here0.
 pose proof (ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ here0 (under _ _ _ dz)) as same.
 eapply ArithmeticFactTransport.transport;[|apply under;exact st];repeat first [split|apply eq_reflexivity|exact same|exact tt].
Defined.
Theorem at_digit G p W T n t v len L j z (mp:derives G (frm p))(mw:derives G (model W T (Succ W)))(budget:derives G (Le (cost p) W))
 (start:derives G (scope W T n t))(h:derives G (hist (p 0)(p 5)n t v len L))(idx:derives G (Le j len))(target:derives G (digit L (Succ(p 0)) j z)):derives G (scope W T n z).
Proof.
 pose (s:=fields p n L len v j W T z).
 assert (advance:ArithmeticRankedHistoryDescent.rule G physical s).
 { intros J f m i a b hi da db step old. change (derives J (choice (rn f W)(rn f T)(rn f j)(rn f z)(Succ i)(rn f n)a)) in old.
   change (derives J (choice (rn f W)(rn f T)(rn f j)(rn f z)i(rn f n)b)).
   eapply or_elim;[exact old|apply or_left,here|].
   pose proof (m _ target) as dz;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dz.
   eapply (select _ (rn f W)(rn f T)(rn f L)(Succ(rn f(p 0))));[apply ArithmeticDiscreteOrder.reflects;eapply and_left;apply here|apply under;exact dz|apply under;exact db|].
   pose proof (m _ mp) as pm;rewrite ArithmeticParallelPassObservation.frame_rename in pm;pose proof (m _ mw) as wm;rewrite model_rename in wm.
   pose proof (m _ budget) as budget0;cbn [rename_formula] in budget0;rewrite ArithmeticObservedPassScope.cost_ren in budget0.
   eapply (ArithmeticObservedPassScope.destination _ (ren f p) (rn f W)(rn f T));[apply under;exact pm|apply or_right,under;exact step|apply under;exact wm|eapply and_right;apply here|apply under;exact wm|apply under;exact budget0]. }
 pose (init:=select _ _ _ _ _ _ _ _ _ _ idx target (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h) start).
 pose (out:=ArithmeticRankedHistoryDescent.descend G physical s t advance h init).
 eapply or_elim;[exact out|apply here|apply false_elim].
 assert (no:derives _ (Eq (Succ j) Zero)) by (eapply forward;[apply arithmetic,order_zero|eapply and_left;apply here]).
 eapply imp_elim;[apply arithmetic,successor_nonzero|exact no].
Qed.
End ArithmeticGuardedHistoryScope.
Print Assumptions ArithmeticGuardedHistoryScope.at_digit.
